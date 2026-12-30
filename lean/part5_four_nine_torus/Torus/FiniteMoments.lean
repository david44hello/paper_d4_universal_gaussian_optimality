-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.Weights

/-!
# Finite moments of the ternary support in Part V.2

The square moments determine the slice masses. Differences of mixed moments
isolate the individual signs, and the one-cosine tensors isolate their triple
products. Each two-sine moment has contributions from just two slices.
-/

@[expose] public section

noncomputable section

namespace Torus.Weights

def rc (u : ZMod 3) : ℝ := if u = 0 then 1 else -1 / 2

def rs (u : ZMod 3) : ℝ :=
  if u = 0 then 0 else (Real.sqrt 3 / 2) * (if u = 1 then 1 else -1)

/-- Evaluate a function against the mass at zero and the 32 signed triples. -/
def ev (w : Fin 4 → Slice) (f : (Fin 4 → ZMod 3) → ℝ) : ℝ :=
  (1 / 9) * f 0 + ∑ i, ∑ a, ∑ b, ∑ c, w i a b c * f (point i a b c)

@[simp] theorem rc_zero : rc 0 = 1 := by simp [rc]
@[simp] theorem rs_zero : rs 0 = 0 := by simp [rs]

@[simp] theorem rc_ternarySign (a : Fin 2) : rc (ternarySign a) = -1 / 2 := by
  fin_cases a <;> simp [rc, ternarySign]

@[simp] theorem rs_ternarySign (a : Fin 2) :
    rs (ternarySign a) = (Real.sqrt 3 / 2) * sign a := by
  have h : (-1 : ZMod 3) ≠ 1 := by decide
  fin_cases a <;> simp [rs, sign, ternarySign, h]

theorem rc_point (i j : Fin 4) (a b c : Fin 2) :
    rc (point i a b c j) = if i = j then 1 else -1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [point]

private theorem diag_mixed (u : ZMod 3) : rc u * rs u = (-1 / 2) * rs u := by
  by_cases h : u = 0 <;> simp [rc, h]

private theorem moment_scale (f g : Slice) (d : ℝ) :
    moment f (fun a b c => d * g a b c) = d * moment f g := by
  simp only [moment, Finset.mul_sum, mul_left_comm d]

private theorem moment_zero (f : Slice) : moment f (fun _ _ _ => 0) = 0 := by
  simp [moment]

private theorem ev_moments (w : Fin 4 → Slice) (f : (Fin 4 → ZMod 3) → ℝ) :
    ev w f = (1 / 9) * f 0 + ∑ i, moment (w i) (fun a b c => f (point i a b c)) :=
  rfl

private theorem ev_sub (w : Fin 4 → Slice) (f g : (Fin 4 → ZMod 3) → ℝ) :
    ev w (fun u => f u - g u) = ev w f - ev w g := by
  simp only [ev, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem ev_const (w : Fin 4 → Slice) (d : ℝ) :
    ev w (fun _ => d) = ev w (fun _ => 1) * d := by
  simp [ev, add_mul, Finset.sum_mul]

/-- A test supported on the origin and a single slice. -/
private theorem ev_slice (w : Fin 4 → Slice) (i : Fin 4) (f : (Fin 4 → ZMod 3) → ℝ)
    (d : ℝ) (g : Slice)
    (hf : ∀ k a b c, f (point k a b c) = if k = i then d * g a b c else 0) :
    ev w f = (1 / 9) * f 0 + d * moment (w i) g := by
  rw [ev_moments, Finset.sum_eq_single i]
  · simp only [hf, ite_true, moment_scale]
  · intro k _ hki
    simp [hf, hki, moment_zero]
  · simp

variable {w : Fin 4 → Slice}

private theorem slice_mass (htotal : ev w (fun _ => 1) = 1) (i : Fin 4)
    (hsq : ev w (fun u => rc (u i) ^ 2) = 1 / 2) :
    (∑ a, ∑ b, ∑ c, w i a b c) = 2 / 9 := by
  have he := ev_slice w i (fun u => rc (u i) ^ 2 - 1 / 4) (3 / 4) (fun _ _ _ => 1) (by
    intro k a b c
    rw [rc_point]
    split <;> norm_num)
  rw [ev_sub, hsq, ev_const, htotal] at he
  simp only [Pi.zero_apply, rc_zero, one_pow, moment, mul_one] at he
  linarith only [he]

/-- Subtract the diagonal mixed moment. Off slice i the two integrands agree. -/
private theorem slice_single (hmixed : ∀ i j, ev w (fun u => rc (u i) * rs (u j)) = 0)
    (i j : Fin 4) (g : Slice)
    (hg : ∀ a b c, rs (point i a b c j) = Real.sqrt 3 / 2 * g a b c) :
    moment (w i) g = 0 := by
  have he := ev_slice w i (fun u => rc (u i) * rs (u j) - rc (u j) * rs (u j))
      (3 / 2 * (Real.sqrt 3 / 2)) g (by
    intro k a b c
    rw [diag_mixed, rc_point]
    by_cases h : k = i
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl, hg]
      ring
    · rw [ite_eq_right h, ite_eq_right h, sub_self])
  rw [ev_sub, hmixed, hmixed] at he
  simp only [Pi.zero_apply, rs_zero, mul_zero, sub_self, zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

private theorem slice_triple (i : Fin 4)
    (ht : ev w (fun u => ∏ j, if j = i then rc (u j) else rs (u j)) = 0) :
    moment (w i) (fun a b c => sign a * sign b * sign c) = 0 := by
  have he := ev_slice w i (fun u => ∏ j, if j = i then rc (u j) else rs (u j))
      ((Real.sqrt 3 / 2) ^ 3) (fun a b c => sign a * sign b * sign c) (by
    intro k a b c
    fin_cases i <;> fin_cases k <;> simp [Fin.prod_univ_four, point] <;> ring)
  have hz : (∏ j, if j = i then rc 0 else rs 0) = 0 := by
    fin_cases i <;> simp [Fin.prod_univ_four]
  rw [ht] at he
  simp only [Pi.zero_apply, hz, mul_zero, zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

private theorem scaled_pair (x y : ℝ) :
    Real.sqrt 3 / 2 * x * (Real.sqrt 3 / 2 * y) = (Real.sqrt 3 / 2) ^ 2 * (x * y) := by
  ring

private theorem cancel_pair (x y : ℝ) :
    (Real.sqrt 3 / 2) ^ 2 * x + (Real.sqrt 3 / 2) ^ 2 * y = 0 ↔ x + y = 0 := by
  rw [← mul_add, mul_eq_zero, or_iff_right (by positivity)]

/-- The four families of real moments used in the finite sign classification. -/
theorem constraints_of_moments (w : Fin 4 → Slice)
    (hnonneg : ∀ i a b c, 0 ≤ w i a b c)
    (htotal : ev w (fun _ => 1) = 1)
    (hsquare : ∀ i, ev w (fun u => rc (u i) ^ 2) = 1 / 2)
    (hmixed : ∀ i j, ev w (fun u => rc (u i) * rs (u j)) = 0)
    (himagPair : ∀ i j, i ≠ j → ev w (fun u => rs (u i) * rs (u j)) = 0)
    (htensor : ∀ i, ev w (fun u => ∏ j, if j = i then rc (u j) else rs (u j)) = 0) :
    Constraints w := by
  have p01 := himagPair 0 1 (by decide)
  have p02 := himagPair 0 2 (by decide)
  have p03 := himagPair 0 3 (by decide)
  have p12 := himagPair 1 2 (by decide)
  have p13 := himagPair 1 3 (by decide)
  have p23 := himagPair 2 3 (by decide)
  simp [ev_moments, Fin.sum_univ_four, point, scaled_pair, moment_scale, moment_zero,
    cancel_pair] at p01 p02 p03 p12 p13 p23
  refine ⟨hnonneg, fun i => slice_mass htotal i (hsquare i), ?_, ?_, ?_,
    fun i => slice_triple i (htensor i), p01, p02, p03, p12, p13, p23⟩
  · intro i
    apply slice_single hmixed i (![1, 0, 0, 0] i)
    intro a b c
    fin_cases i <;> simp [point]
  · intro i
    apply slice_single hmixed i (![2, 2, 1, 1] i)
    intro a b c
    fin_cases i <;> simp [point]
  · intro i
    apply slice_single hmixed i (![3, 3, 3, 2] i)
    intro a b c
    fin_cases i <;> simp [point]

end Torus.Weights

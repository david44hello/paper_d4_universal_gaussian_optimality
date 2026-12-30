-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.ScalarCertCompute

@[expose] public section

namespace D4LayerOptimality

/-- Opaque-headed wrapper around `decide (a < b)` so kernel `isDefEq` matches arguments without reducing `decide`. -/
def intLtBool (a b : ℤ) : Bool := decide (a < b)

theorem intLtBool_sound {a b : ℤ} (h : intLtBool a b = true) : a < b :=
  of_decide_eq_true h

/-- Outward-rounded check for `T₁(β, z) + T₂(β, z) > 0` on box `(i, j) ∈ {0..15} × {0..15}`
covering `(β, z) ∈ [1.89, 2.53] × [0.5, 1.0]`. -/
def checkHhatBox (idx : ℕ) : Bool :=
  let i : ℤ := (idx / 16 : ℕ)
  let j : ℤ := (idx % 16 : ℕ)
  let bL : ℤ := 1890000000000 + i * 40000000000
  let bR : ℤ := bL + 40000000000
  let zL : ℤ := 500000000000 + j * 31250000000
  let zR : ℤ := zL + 31250000000
  let omz := FP_S - zL
  let tmz := 2 * FP_S - zL
  let lhs := expNegLo (mulHi bR (mulHi omz omz)) + 2 * expNegLo (mulHi bR (mulHi tmz tmz))
  let opz := FP_S + zL
  let tpz := 2 * FP_S + zL
  let rhs := expNegHi (mulLo bL (mulLo opz opz)) +
    2 * expNegHi (mulLo bL (mulLo tpz tpz)) +
    4 * mulHi (mulHi bL zR) (expNegHi bL + 4 * expNegHi (4 * bL))
  intLtBool rhs lhs

def checkHhatPow2 (start : ℕ) : ℕ → Bool
  | 0 => checkHhatBox start
  | k + 1 => checkHhatPow2 start k && checkHhatPow2 (start + 2 ^ k) k

lemma checkHhatPow2_sound {start k : ℕ} (h : checkHhatPow2 start k = true)
    {idx : ℕ} (h1 : start ≤ idx) (h2 : idx < start + 2 ^ k) :
    checkHhatBox idx = true := by
  induction k generalizing start with
  | zero =>
    have : idx = start := by omega
    subst this; exact h
  | succ k ih =>
    simp only [checkHhatPow2, Bool.and_eq_true] at h
    by_cases hlt : idx < start + 2 ^ k
    · exact ih h.1 h1 hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at h2; omega)

theorem hhat_box_0 : checkHhatPow2 0 6 = true := by decide
theorem hhat_box_1 : checkHhatPow2 64 6 = true := by decide
theorem hhat_box_2 : checkHhatPow2 128 6 = true := by decide
theorem hhat_box_3 : checkHhatPow2 192 6 = true := by decide

theorem checkHhatBox_all {idx : ℕ} (h : idx < 256) : checkHhatBox idx = true := by
  by_cases h0 : idx < 64
  · exact checkHhatPow2_sound hhat_box_0 (by omega) h0
  · by_cases h1 : idx < 128
    · exact checkHhatPow2_sound hhat_box_1 (by omega) h1
    · by_cases h2 : idx < 192
      · exact checkHhatPow2_sound hhat_box_2 (by omega) h2
      · exact checkHhatPow2_sound hhat_box_3 (by omega) h

theorem checkHhatBox_lt {idx : ℕ} (h : idx < 256) :
    let i : ℤ := (idx / 16 : ℕ)
    let j : ℤ := (idx % 16 : ℕ)
    let bL : ℤ := 1890000000000 + i * 40000000000
    let bR : ℤ := bL + 40000000000
    let zL : ℤ := 500000000000 + j * 31250000000
    let zR : ℤ := zL + 31250000000
    let omz := FP_S - zL
    let tmz := 2 * FP_S - zL
    let lhs := expNegLo (mulHi bR (mulHi omz omz)) + 2 * expNegLo (mulHi bR (mulHi tmz tmz))
    let opz := FP_S + zL
    let tpz := 2 * FP_S + zL
    let rhs := expNegHi (mulLo bL (mulLo opz opz)) +
      2 * expNegHi (mulLo bL (mulLo tpz tpz)) +
      4 * mulHi (mulHi bL zR) (expNegHi bL + 4 * expNegHi (4 * bL))
    rhs < lhs :=
  intLtBool_sound (checkHhatBox_all h)

end D4LayerOptimality

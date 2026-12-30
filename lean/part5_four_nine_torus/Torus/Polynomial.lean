-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The polynomial of §V.1

We work with the numerator of the trigonometric polynomial. Nonpositivity forces
a negative product. After permutation and a possible simultaneous sign change,
the entries are `u, -x, -y, -z` with positive magnitudes.
-/

namespace Torus.Polynomial

/-- Three-variable AM–GM with the equality conditions, by factoring the gap. -/
private theorem amgm {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 ∧
    (27 * (x * y * z) = (x + y + z) ^ 3 → x = y ∧ x + y = 2 * z) := by
  have gap : 4 * ((x + y + z) ^ 3 - 27 * (x * y * z)) =
      (x + y - 2 * z) ^ 2 * (4 * (x + y) + z) + (x - y) ^ 2 * (27 * z) := by ring
  have h₁ : 0 ≤ (x + y - 2 * z) ^ 2 * (4 * (x + y) + z) := by positivity
  have h₂ : 0 ≤ (x - y) ^ 2 * (27 * z) := by positivity
  refine ⟨by linarith only [gap, h₁, h₂], fun heq => ?_⟩
  rw [heq, sub_self, mul_zero] at gap
  obtain ⟨h₃, h₄⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp gap.symm
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₄).resolve_right (by positivity))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₃).resolve_right (by positivity)))⟩

/-- The bound at `u = 1` forces equality also in AM–GM and in `u ≤ 1`. -/
private theorem exceptional {u x y z : ℝ} (hu : u ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z ≤ 3)
    (h : 1 + 4 * (u - (x + y + z)) ^ 2 ≤ 16 * (u * (x * y * z))) :
    u = 1 ∧ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 1 / 2 := by
  obtain ⟨ham, heq⟩ := amgm hx hy hz
  set s := x + y + z with hsum
  have hp : u * (x * y * z) ≤ x * y * z := mul_le_of_le_one_left (by positivity) hu
  have hs₁ : 1 < s := by
    by_contra! hsmall
    have hc : s ^ 3 ≤ 1 := pow_le_one₀ (by unfold s; positivity) hsmall
    linarith only [h, hp, ham, hc, sq_nonneg (u - s)]
  have hsq : (1 - s) ^ 2 ≤ (u - s) ^ 2 := by
    rw [← neg_sq (1 - s), ← neg_sq (u - s), neg_sub, neg_sub]
    exact (sq_le_sq₀ (sub_nonneg.mpr hs₁.le) (sub_nonneg.mpr (hu.trans hs₁.le))).mpr
      (sub_le_sub_left hu s)
  have hfactor : 0 < 15 - 4 * s := by linarith only [hs]
  have hzero : (3 - 2 * s) ^ 2 * (15 - 4 * s) = 0 := by
    exact le_antisymm (by linarith only [h, hsq, hp, ham]) (by positivity)
  have hsum' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right hfactor.ne')
  have hu' : u = 1 := (mul_eq_right₀ (show x * y * z ≠ 0 by positivity)).mp
    (le_antisymm hp (by linarith only [h, hsq, ham, hzero]))
  obtain ⟨hxy, hyz⟩ := heq (le_antisymm ham (by linarith only [h, hsq, hp, hzero]))
  refine ⟨hu', ?_, ?_, ?_⟩ <;> linarith only [hsum, hsum', hxy, hyz]

variable {a b c d : ℝ}

private theorem one_positive (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (nb : b < 0) (nc : c < 0) (nd : d < 0)
    (h : 1 + 4 * (a + b + c + d) ^ 2 + 16 * a * b * c * d ≤ 0) :
    a = 1 ∧ b = -1 / 2 ∧ c = -1 / 2 ∧ d = -1 / 2 := by
  obtain ⟨ea, eb, ec, ed⟩ := exceptional (abs_le.mp ha).2
    (neg_pos.mpr nb) (neg_pos.mpr nc) (neg_pos.mpr nd)
    (by linarith only [(abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp hd).1])
    (by linarith only [h])
  exact ⟨ea, by linarith only [eb], by linarith only [ec], by linarith only [ed]⟩

private theorem one_negative (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (h : 1 + 4 * (a + b + c + d) ^ 2 + 16 * a * b * c * d ≤ 0) :
    a = -1 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 1 / 2 := by
  obtain ⟨ea, eb, ec, ed⟩ := exceptional (u := -a) (by linarith only [(abs_le.mp ha).1])
    pb pc pd (by linarith only [(abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).2])
    (by linarith only [h])
  exact ⟨by linarith only [ea], eb, ec, ed⟩

private theorem classify (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h : 1 + 4 * (a + b + c + d) ^ 2 + 16 * a * b * c * d ≤ 0) :
    1 + 4 * (a + b + c + d) ^ 2 + 16 * a * b * c * d = 0 ∧
    ((a = 1 ∧ b = -1 / 2 ∧ c = -1 / 2 ∧ d = -1 / 2) ∨
     (a = -1 / 2 ∧ b = 1 ∧ c = -1 / 2 ∧ d = -1 / 2) ∨
     (a = -1 / 2 ∧ b = -1 / 2 ∧ c = 1 ∧ d = -1 / 2) ∨
     (a = -1 / 2 ∧ b = -1 / 2 ∧ c = -1 / 2 ∧ d = 1) ∨
     (a = -1 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 1 / 2) ∨
     (a = 1 / 2 ∧ b = -1 ∧ c = 1 / 2 ∧ d = 1 / 2) ∨
     (a = 1 / 2 ∧ b = 1 / 2 ∧ c = -1 ∧ d = 1 / 2) ∨
     (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = -1)) := by
  have hp : a * b * (c * d) < 0 := by linarith only [h, sq_nonneg (a + b + c + d)]
  simp only [mul_neg_iff, mul_pos_iff] at hp
  rcases hp with
    ⟨⟨pa, pb⟩ | ⟨na, nb⟩, ⟨pc, nd⟩ | ⟨nc, pd⟩⟩ |
    ⟨⟨pa, nb⟩ | ⟨na, pb⟩, ⟨pc, pd⟩ | ⟨nc, nd⟩⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_negative hd ha hb hc pa pb pc (by linarith only [h])
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_negative hc ha hb hd pa pb pd (by linarith only [h])
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_positive hc ha hb hd na nb nd (by linarith only [h])
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_positive hd ha hb hc na nb nc (by linarith only [h])
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_negative hb ha hc hd pa pc pd (by linarith only [h])
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_positive ha hb hc hd nb nc nd h
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_negative ha hb hc hd pb pc pd h
    norm_num
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := one_positive hb ha hc hd na nc nd (by linarith only [h])
    norm_num

/-- The numerator of the polynomial in §V.1 is nonnegative on the unit cube. -/
theorem nonneg (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    0 ≤ 1 + 4 * (a + b + c + d) ^ 2 + 16 * a * b * c * d :=
  le_of_not_gt fun h => h.ne (classify ha hb hc hd h.le).1

/-- The eight zeros, ordered first by the sign and then by the exceptional index. -/
theorem eq_zero_iff (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    1 + 4 * (a + b + c + d) ^ 2 + 16 * a * b * c * d = 0 ↔
    (a = 1 ∧ b = -1 / 2 ∧ c = -1 / 2 ∧ d = -1 / 2) ∨
    (a = -1 / 2 ∧ b = 1 ∧ c = -1 / 2 ∧ d = -1 / 2) ∨
    (a = -1 / 2 ∧ b = -1 / 2 ∧ c = 1 ∧ d = -1 / 2) ∨
    (a = -1 / 2 ∧ b = -1 / 2 ∧ c = -1 / 2 ∧ d = 1) ∨
    (a = -1 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 1 / 2) ∨
    (a = 1 / 2 ∧ b = -1 ∧ c = 1 / 2 ∧ d = 1 / 2) ∨
    (a = 1 / 2 ∧ b = 1 / 2 ∧ c = -1 ∧ d = 1 / 2) ∨
    (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = -1) := by
  refine ⟨fun h => (classify ha hb hc hd h.le).2, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

end Torus.Polynomial

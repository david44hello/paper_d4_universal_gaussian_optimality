-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.LatticeLift
public import Torus.PeriodicPhases

/-! Identify the cosets in the two Euclidean lifts by their phases. -/
@[expose] public section
noncomputable section
namespace Torus.Transfer
open Weights
open scoped Real

def center (m : ℕ) (a : Point) : V :=
  WithLp.toLp 2 fun i => scale m * ((a.val i).arg / (2 * π))

private theorem phase_add_real (u v : ℝ) : cyclePhase (u + v) = cyclePhase u * cyclePhase v := by
  unfold cyclePhase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem raw_center (m : ℕ) (a : Point) (x : V) (i : I4) :
    rawPhases m (center m a + scale m • x) i = a.val i * cyclePhase (x i) := by
  have hs := (scale_pos m).ne'
  simp only [rawPhases, center, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hs]
  rw [phase_add_real, cyclePhase_arg (a.property.1 i)]

theorem phase_third (n : ℤ) : cyclePhase ((n : ℝ)/3) = Torus.root (n : ZMod 3) := by
  obtain ⟨r,k,he,hr⟩ : ∃ r k : ℤ, n = r + 3*k ∧ (r = 0 ∨ r = 1 ∨ r = -1) := by
    by_cases h : n % 3 = 2
    · exact ⟨-1,n/3+1,by omega, by simp⟩
    exact ⟨n%3,n/3,by omega,by omega⟩
  have ha : cyclePhase ((n : ℝ)/3) = cyclePhase ((r : ℝ)/3) := by
    apply (cyclePhase_eq_iff _ _).mpr
    refine ⟨k, ?_⟩
    rw [he]
    push_cast
    ring
  have hb : (n : ZMod 3) = (r : ZMod 3) := by
    rw [he, Int.cast_add, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul, add_zero]
  rw [ha, hb]
  have hs : 2 * π * (1 / 3) = π - π / 3 := by ring
  have ht : 2 * π * (-1 / 3) = -(π - π / 3) := by ring
  have hn : (-1 : ZMod 3) ≠ 1 := by decide
  rcases hr with rfl|rfl|rfl
  · simp [cyclePhase]
  · apply Complex.ext <;> rw [Int.cast_one, Int.cast_one] <;>
      simp only [cyclePhase, hs, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      norm_num [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Torus.root]
  · apply Complex.ext <;> rw [Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one] <;>
      simp only [cyclePhase, ht, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      norm_num [hn, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Torus.root]

private theorem signed_third (b : Fin 2) (n : ℤ) :
    cyclePhase (flipSign b * ((n : ℝ)/3)) = Torus.root (ternarySign b * (n : ZMod 3)) := by
  fin_cases b
  · simpa [flipSign, ternarySign] using phase_third n
  · simpa [flipSign, ternarySign, neg_div] using phase_third (-n)

private theorem raw_grid (a : Point) (v : Variant) (s t : ℤ) :
    rawPhases 9 (center 9 a + scale 9 • signed v (gridVec s t)) =
      fun i => a.val i * Torus.root (codeword v (s : ZMod 3) (t : ZMod 3) i) := by
  funext i
  rw [raw_center, signed_apply]
  fin_cases i
  · simp [signs, gridVec, codeword, phase_third]
  · simp [signs, gridVec, codeword, signed_third]
  · simpa [signs, gridVec, codeword] using
      congrArg (fun z => a.val 2 * z) (signed_third v.2.1 (s+t))
  · simpa [signs, gridVec, codeword] using
      congrArg (fun z => a.val 3 * z) (signed_third v.2.2 (s-t))

private theorem project_same {x y : Point} {z : Phases}
    (hx : x.val = z ∨ x.val = -z) (hy : y.val = z ∨ y.val = -z) : x = y := by
  have hn := no_opposite y x
  rw [Subtype.ext_iff]
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact hx.trans hy.symm
  · exact (hn (by rw [hx,hy,neg_neg])).elim
  · exact (hn (by rw [hx,hy])).elim
  · exact hx.trans hy.symm

theorem projection_grid (a : Point) (v : Variant) (s t : ℤ) :
    projectPoint 9 (center 9 a + scale 9 • signed v (gridVec s t)) =
    code a v ((s : ZMod 3),(t : ZMod 3)) := by
  have hp := projectPoint_cases 9 (center 9 a + scale 9 • signed v (gridVec s t))
  rw [raw_grid] at hp
  refine project_same hp ?_
  exact project_cases _ (fun i => by simp [a.property.1])

theorem projection_half (a : Point) (k : I4) :
    projectPoint 4 (center 4 a + scale 4 • halfGrid k) = fourTranslate a k := by
  have he : rawPhases 4 (center 4 a + scale 4 • halfGrid k) = (fourTranslate a k).val := by
    funext i
    rw [raw_center]
    have hhalf : cyclePhase (1 / 2) = -1 := by
      simpa [show cyclePhase 0 = 1 by simp [cyclePhase]] using cyclePhase_half 0
    have hz : cyclePhase 0 = 1 := by simp [cyclePhase]
    simp only [halfGrid, WithLp.ofLp_toLp, fourTranslate, fourSign]
    split
    · simp [hz]
    · rw [show (1 - (-1 : ℝ))/4 = 1/2 by norm_num, hhalf]
      simp
  have hp := projectPoint_cases 4 (center 4 a + scale 4 • halfGrid k)
  rw [he] at hp
  exact project_same hp (Or.inl rfl)

end Torus.Transfer

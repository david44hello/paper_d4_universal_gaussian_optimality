-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Transfer

/-! Physical shifts modulo the scaled reciprocal checkerboard. -/
@[expose] public section
noncomputable section
namespace Torus.Transfer
open scoped Real

def cyclePhase (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)

theorem cyclePhase_arg {z : ℂ} (hz : ‖z‖ = 1) :
    cyclePhase (z.arg / (2 * π)) = z := by
  rw [cyclePhase, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem cyclePhase_eq_iff (s t : ℝ) :
    cyclePhase s = cyclePhase t ↔ ∃ n : ℤ, s = t + n := by
  rw [cyclePhase, cyclePhase, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have h : ((2 * π * t : ℝ) : ℂ) * Complex.I + n * (2 * (π : ℂ) * Complex.I) =
      ((2 * π * (t + n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj, mul_right_inj' (by positivity)]

theorem cyclePhase_half (s : ℝ) : cyclePhase (s + 1 / 2) = -cyclePhase s := by
  unfold cyclePhase
  rw [show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, Complex.ofReal_add,
    add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

def rawPhases (m : ℕ) (x : V) : Phases := fun i => cyclePhase (x i / scale m)

theorem projectPoint_cases (m : ℕ) (x : V) :
    (projectPoint m x).val = rawPhases m x ∨ (projectPoint m x).val = -rawPhases m x :=
  project_cases _ (fun _ => Complex.norm_exp_ofReal_mul_I _)

theorem projectPoint_raw_iff (m : ℕ) (x y : V) :
    projectPoint m x = projectPoint m y ↔
      rawPhases m x = rawPhases m y ∨ rawPhases m x = -rawPhases m y := by
  have hn := no_opposite (projectPoint m y) (projectPoint m x)
  rw [Subtype.ext_iff]
  rcases projectPoint_cases m x with hx | hx <;>
    rcases projectPoint_cases m y with hy | hy <;>
    rw [hx, hy] at hn ⊢ <;> simp only [ne_eq, neg_neg, neg_eq_iff_eq_neg] at hn ⊢ <;>
    tauto

/-- Projection forgets exactly the physical periods, for every choice of scale. -/
theorem projectPoint_eq_iff (m : ℕ) (x y : V) :
    projectPoint m x = projectPoint m y ↔ ∃ z : Period, x = y + gamma m z := by
  have hs := (scale_pos m).ne'
  have aux (b : Bool) :
      (∀ i, cyclePhase (x i / scale m) =
        cyclePhase (y i / scale m + (if b then 1 / 2 else 0))) ↔
        ∃ k : IntVec, x = y + gamma m (cosetPoint (b, k)) := by
    simp_rw [cyclePhase_eq_iff]
    constructor
    · intro h
      choose k hk using h
      refine ⟨k, ?_⟩
      ext i
      simp only [gamma, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cosetPoint, embed,
        offset]
      have hi := hk i
      field_simp at hi
      linarith
    · rintro ⟨k, hk⟩ i
      refine ⟨k i, ?_⟩
      rw [hk]
      simp only [gamma, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cosetPoint, embed,
        offset]
      field_simp
      ring
  have h₀ := aux false
  have h₁ := aux true
  simp only [Bool.false_eq_true, ite_false, add_zero] at h₀
  simp only [ite_true, cyclePhase_half] at h₁
  rw [projectPoint_raw_iff, funext_iff, funext_iff (f := rawPhases m x) (g := -rawPhases m y)]
  simp only [rawPhases, Pi.neg_apply, h₀, h₁]
  constructor
  · rintro (⟨k,hk⟩ | ⟨k,hk⟩)
    · exact ⟨cosetPoint (false,k), hk⟩
    · exact ⟨cosetPoint (true,k), hk⟩
  · rintro ⟨z,hz⟩
    obtain ⟨⟨b,k⟩, rfl⟩ := cosetPoint_bijective.2 z
    cases b
    · exact .inl ⟨k,hz⟩
    · exact .inr ⟨k,hz⟩

end Torus.Transfer

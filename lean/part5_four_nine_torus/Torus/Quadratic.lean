-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.QuadraticBound

/-!
# Quadratic vanishing of the residual on the common-sign quotient

The final statements use the sup norm on four complex coordinates. We choose
a nearest sign separately at each regular cosine and account for the common
sign used to project the translated node into the section.
-/

@[expose] public section
noncomputable section
namespace Torus.Quadratic
open Chamber Set
open scoped ComplexConjugate

private theorem sq_chord (z w : ℂ) :
    ‖z-w‖^2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem chord_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z-1‖^2 = 2*(1-z.re) := by
  rw [sq_chord, Complex.one_re, Complex.one_im]
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz] at h
  linarith

private theorem chord_half {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w.re = -1/2 ∧ ‖z-w‖^2 ≤ 4*(z.re + 1/2)^2 := by
  let s := Real.sqrt 3 / 2
  have hs : s^2 = 3/4 := by norm_num [s, div_pow, Real.sq_sqrt]
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hz' := Complex.sq_norm_sub_sq_re z
  rw [hz] at hz'
  have h1 : (z.re - 1/2)^2 ≤ 9/4 := by
    have hab := Complex.abs_re_le_norm z
    rw [hz] at hab
    nlinarith [(abs_le.mp hab).1, (abs_le.mp hab).2]
  have h2 : (|z.im|-s)^2 ≤ 3*(z.re+1/2)^2 := by
    have ha : 3/4 ≤ (|z.im|+s)^2 := by
      nlinarith [mul_nonneg (abs_nonneg z.im) hs0]
    have he : (|z.im|-s)*(|z.im|+s) = -(z.re+1/2)*(z.re-1/2) := by
      linarith only [hs, hz', sq_abs z.im]
    have hi := mul_le_mul_of_nonneg_left ha (sq_nonneg (|z.im|-s))
    rw [← mul_pow, he, mul_pow, neg_sq] at hi
    linarith only [hi, mul_le_mul_of_nonneg_left h1 (sq_nonneg (z.re+1/2))]
  rcases le_total 0 z.im with h|h
  · refine ⟨⟨-1/2,s⟩, ?_, rfl, ?_⟩
    · simp [Complex.norm_eq_sqrt_sq_add_sq, hs]
      norm_num
    · rw [abs_of_nonneg h] at h2
      rw [sq_chord]
      dsimp
      linarith
  · refine ⟨⟨-1/2,-s⟩, ?_, rfl, ?_⟩
    · simp [Complex.norm_eq_sqrt_sq_add_sq, hs]
      norm_num
    · rw [abs_of_nonpos h] at h2
      rw [sq_chord]
      dsimp
      linarith

private theorem orient (x y : Point) (q B : ℝ) :
    ∃ (σ : Equiv.Perm I4) (z : Phases) (u : Vec),
      (z = rel y x ∨ z = -rel y x) ∧ (∀ i, (z (σ i)).re = u i) ∧
      u ∈ cube ∧ Oriented u ∧ gap q B u = residual q B (x,y) := by
  let a := cosines (x,y)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |a i|)
    Finset.univ_nonempty
  let σ := Equiv.swap (0:I4) j
  have hσ : σ 0 = j := Equiv.swap_apply_left _ _
  have hm : a ∘ σ ∈ cube := cube_iff.mpr fun i ↦ cube_iff.mp (cosines_mem (x,y)) (σ i)
  have he : gap q B (a ∘ σ) = residual q B (x,y) := by
    rw [← gap_residual, gap, gap, F, F, Symmetry.W_perm, sym_E.perm]
    rfl
  rcases le_total 0 (a j) with hp|hp
  · refine ⟨σ, rel y x, a ∘ σ, Or.inl rfl, fun _ ↦ rfl, hm, ?_, he⟩
    intro i
    simpa only [Function.comp_apply, hσ, abs_of_nonneg hp] using hj (σ i) (Finset.mem_univ _)
  · refine ⟨σ, -rel y x, -(a ∘ σ), Or.inr rfl, fun _ ↦ rfl, neg_mem_cube hm, ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, hσ, Pi.neg_apply, abs_neg, abs_of_nonpos hp]
        using hj (σ i) (Finset.mem_univ _)
    · rw [← he, gap, gap, F, F, Symmetry.W_neg, sym_E.neg]
      rfl

private theorem round {u : Vec} (hu : u ∈ cube) {z : Phases} (hn : ∀ i, ‖z i‖ = 1)
    {σ : Equiv.Perm I4} (hz : ∀ i, (z (σ i)).re = u i) :
    ∃ w : Phases, (∀ i, ‖w i‖ = 1) ∧ (∀ i, (w (σ i)).re = base i) ∧
      ∀ i, ‖z i - w i‖^2 ≤ 4 * size u := by
  have ha : 0 ≤ 1 - u 0 := sub_nonneg.mpr (hu.2 0)
  have aux (i : I4) : ∃ w : ℂ, ‖w‖ = 1 ∧ w.re = base i ∧
      ‖z (σ i) - w‖^2 ≤ 4 * size u := by
    by_cases hi : i = 0
    · subst i
      refine ⟨1, norm_one, rfl, ?_⟩
      rw [chord_one (hn _), hz]
      unfold size
      linarith only [ha, sq_nonneg (u 1+1/2), sq_nonneg (u 2+1/2), sq_nonneg (u 3+1/2)]
    obtain ⟨w,hw,hr,hd⟩ := chord_half (hn (σ i))
    rw [hz] at hd
    refine ⟨w, hw, ?_, hd.trans ?_⟩
    · fin_cases i <;> first | exact hr | exact (hi rfl).elim
    · have h := (show ∀ j : I4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 by decide) i hi
      unfold size
      rcases h with rfl|rfl|rfl <;>
        linarith only [ha, sq_nonneg (u 1+1/2), sq_nonneg (u 2+1/2), sq_nonneg (u 3+1/2)]
  choose w hw hr hd using aux
  refine ⟨w ∘ σ.symm, fun _ ↦ hw _, ?_, ?_⟩
  · intro i
    simpa using hr i
  · intro i
    simpa using hd (σ.symm i)

private theorem translated_node (y : Point) {w : Phases} (hw : ∀ i, ‖w i‖ = 1)
    {σ : Equiv.Perm I4} (hr : ∀ i, (w (σ i)).re = base i) :
    ∃ l : Label, (node y l).val = y.val * w ∨ (node y l).val = -(y.val * w) := by
  have hn : ∀ i, ‖(y.val * w) i‖ = 1 := fun i ↦ by simp [y.property.1, hw]
  let a := project (y.val * w) hn
  have ha : a.val = y.val * w ∨ a.val = -(y.val * w) := project_cases _ _
  have cancel (i : I4) : (y.val i * w i) * conj (y.val i) = w i := by
    rw [mul_comm (y.val i), mul_assoc]
    change w i * rel y y i = _
    simp
  have hb : base = -targetVec := by
    funext i
    fin_cases i <;> norm_num [base, targetVec]
  have ht : Target (cosines (a,y)) := by
    refine ⟨σ, ?_⟩
    rcases ha with ha|ha
    · right
      rw [← hb]
      funext i
      change (a.val (σ i) * conj (y.val (σ i))).re = base i
      rw [ha, Pi.mul_apply, cancel, hr]
    · left
      rw [← neg_neg targetVec, ← hb]
      funext i
      change (a.val (σ i) * conj (y.val (σ i))).re = -base i
      rw [ha, Pi.neg_apply, Pi.mul_apply, neg_mul, cancel, Complex.neg_re, hr]
  obtain ⟨l,hl⟩ := test_zero y a (target_to_zero (a,y) ht)
  exact ⟨l, hl.symm ▸ ha⟩

private theorem chord_le {x y : Point} {z w : Phases} {d : ℝ}
    (hz : z = rel y x ∨ z = -rel y x) (hd : 0 ≤ d)
    (hw : ∀ i, ‖z i - w i‖^2 ≤ d) {l : Label}
    (hl : (node y l).val = y.val * w ∨ (node y l).val = -(y.val * w)) :
    min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ^ 2 ≤ d := by
  have hc : ‖y.val * z - y.val * w‖ ≤ Real.sqrt d := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, ← mul_sub, norm_mul, y.property.1, one_mul]
    exact Real.le_sqrt_of_sq_le (hw i)
  have he : y.val * rel y x = x.val := by
    funext i
    change y.val i * (x.val i * conj (y.val i)) = x.val i
    rw [mul_left_comm]
    change x.val i * rel y y i = _
    simp
  have hmin : min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ≤ Real.sqrt d := by
    rcases hz with rfl|rfl <;> rcases hl with hl|hl <;> rw [hl]
    · rw [he] at hc
      exact min_le_of_left_le hc
    · rw [he] at hc
      rw [← sub_eq_add_neg]
      exact min_le_of_right_le hc
    · rw [mul_neg, he, neg_sub_left, norm_neg, add_comm] at hc
      exact min_le_of_right_le hc
    · rw [mul_neg, he, neg_sub_left, norm_neg, add_comm] at hc
      rw [sub_neg_eq_add]
      exact min_le_of_left_le hc
  exact (pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) hmin 2).trans_eq
    (Real.sq_sqrt hd)

/-- The geometric conversion from the oriented cosine estimate to the
common-sign distance. The constant 4 is independent of the parameters. -/
theorem chord_of_bound {q B c : ℝ} (hc : 0 < c)
    (h : ∀ u ∈ cube, Oriented u → c * size u ≤ gap q B u) (x y : Point) :
    ∃ l : Label, min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ^ 2 ≤
      (4/c) * residual q B (x,y) := by
  obtain ⟨σ,z,u,hz,hr,hu,ho,he⟩ := orient x y q B
  have hn (i : I4) : ‖z i‖ = 1 := by rcases hz with rfl|rfl <;> simp [rel_norm]
  obtain ⟨w,hw,hw',hd⟩ := round hu hn hr
  obtain ⟨l,hl⟩ := translated_node y hw hw'
  refine ⟨l, (chord_le hz (mul_nonneg (by norm_num) (size_nonneg hu)) hd hl).trans ?_⟩
  rw [← he, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [h u hu ho]

/-- A single constant for any compact set of admissible pairs (q,B).
In particular, one can take the union of the two closed slope graphs. -/
theorem compact {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hK : ∀ p ∈ K, Valid p.1 p.2) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, ∀ x y : Point, ∃ l : Label,
      min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ^ 2 ≤
        d * residual p.1 p.2 (x,y) := by
  obtain ⟨c,hc',h⟩ := compact_bound hc hK
  exact ⟨4/c, by positivity, fun p hp ↦ chord_of_bound hc' (h p hp)⟩

/-- Quadratic vanishing at every ternary node in the common-sign quotient. -/
theorem fixed {q B : ℝ} (hq : 0 < q) (h1 : q < 1)
    (hp : SupportingPlane q B) (hr : Rows q B) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : Point, ∃ l : Label,
      min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ^ 2 ≤
        d * residual q B (x,y) := by
  have hk : ∀ p ∈ ({(q,B)} : Set (ℝ × ℝ)), Valid p.1 p.2 := by
    rintro p (rfl : p = (q,B))
    exact ⟨hq,h1,hp,hr⟩
  obtain ⟨d,hd,h⟩ := compact isCompact_singleton hk
  exact ⟨d,hd,h (q,B) rfl⟩

end Torus.Quadratic

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Reduction
public import Torus.ConcreteDeriv
public import Torus.Symmetry

/-! The first and second variations at the distinguished ternary point
are constrained by Hadamard symmetry. -/
@[expose] public section
noncomputable section
namespace Torus

open Set Filter Topology
open Chamber (Vec E F D cube)

variable {q B : ℝ}

theorem sym_W (hq : 0 < q) (h1 : q < 1) : Chamber.Symmetries (W q) :=
  ⟨Symmetry.W_perm q, Symmetry.W_neg q, Symmetry.W_hadamard hq h1⟩

theorem sym_E : Chamber.Symmetries E :=
  ⟨Symmetry.E_perm, Symmetry.E_neg, Symmetry.E_hadamard⟩

theorem sym_F (hq : 0 < q) (h1 : q < 1) (B : ℝ) : Chamber.Symmetries (F q B) := by
  have h := sym_W hq h1
  constructor
  · intro u σ
    simp only [F, h.perm, sym_E.perm]
  · intro u
    simp only [F, h.neg, sym_E.neg]
  · intro a b c d
    simp only [F, h.had, sym_E.had]

theorem cont_F (hq : 0 < q) (h1 : q < 1) (B : ℝ) : ContinuousOn (F q B) cube := by
  intro u hu
  have hx (i : Fin 4) : ContinuousAt (fun v : Vec => p q (v i)) u :=
    (Chamber.hasDerivAt_p hq h1 (hu.1 i)).continuousAt.comp (f := fun v : Vec => v i) (continuous_apply i).continuousAt
  have hy (i : Fin 4) : ContinuousAt (fun v : Vec => p q (-(v i))) u :=
    (Chamber.hasDerivAt_p hq h1 (neg_le_neg (hu.2 i))).continuousAt.comp (f := fun v : Vec => -(v i))
      (continuous_apply i).continuousAt.neg
  apply ContinuousAt.continuousWithinAt
  unfold F W
  simp only [Fin.prod_univ_four]
  apply ContinuousAt.sub
  · apply ContinuousAt.add
    · repeat' first | exact hx _ | apply ContinuousAt.mul
    · repeat' first | exact hy _ | apply ContinuousAt.mul
  · unfold E
    fun_prop

theorem third_forces_pos (hq : 0 < q) (h1 : q < 1)
    (h : 0 < W q ![1,-1,1,-1] - target q - B * (E ![1,-1,1,-1]+3/4)) :
    0 < B := by
  have hc : ∀ i : Fin 4, |(![1,-1/2,-1/2,-1/2] : Vec) i| ≤ 1 :=
    fun i => by fin_cases i <;> norm_num
  have hmin : fourW q ≤ target q := (W_four_bound hq h1 hc).1
  have he : W q ![1,-1,1,-1] = fourW q := by
    norm_num [W, fourW, Fin.prod_univ_four]
    ring
  rw [he, E_tuple] at h
  norm_num at h
  linarith

private def tripleProd (q x y : ℝ) := p q x * p q y ^ 3 + p q (-x) * p q (-y) ^ 3

private theorem triple_W (q x y : ℝ) : W q ![x,y,y,y] = tripleProd q x y := by
  simp [W, Fin.prod_univ_four, tripleProd]
  ring

private theorem triple_identity (hq : 0 < q) (h1 : q < 1) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    tripleProd q (4*x^3-3*x) x = tripleProd q 1 (2*x^2-1) := by
  obtain ⟨t,_,ht⟩ := Chamber.exists_phase hx
  have h := (sym_W hq h1).had 0 (2*t) (2*t) (2*t)
  have hc : Chamber.C (3*t) = 4*x^3-3*x := by
    rw [← ht, Chamber.C, Chamber.C, show 2*Real.pi*(3*t) = 3*(2*Real.pi*t) by ring,
      Real.cos_three_mul]
  have hn : Chamber.C (-t) = x := by simp [Chamber.C, ← ht]
  rw [Chamber.hadamard, show (0+2*t+2*t+2*t)/2 = 3*t by ring,
      show (0+2*t-2*t-2*t)/2 = -t by ring, show (0-2*t+2*t-2*t)/2 = -t by ring,
      show (0-2*t-2*t+2*t)/2 = -t by ring, Chamber.phases, Chamber.phases, hc, hn,
      Chamber.C_zero, Chamber.C_double, ht, triple_W, triple_W] at h
  exact h

private theorem triple_diff (hq : 0 < q) (h1 : q < 1) {x y : ℝ → ℝ} {t v : ℝ}
    (hx : HasDerivAt x 0 t) (hy : HasDerivAt y v t)
    (hx' : x t ∈ Icc (-1 : ℝ) 1) (hy' : y t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun s => tripleProd q (x s) (y s))
      (3*v*(p q (x t) * p q (y t)^3 * D q (y t) -
        p q (-x t) * p q (-y t)^3 * D q (-y t))) t := by
  have hxx := (Chamber.hasDerivAt_p hq h1 hx'.1).comp t hx
  have hyy := (Chamber.hasDerivAt_p hq h1 hy'.1).comp t hy
  have hnx := (Chamber.hasDerivAt_p hq h1 (neg_le_neg hx'.2)).comp t hx.neg
  have hny := (Chamber.hasDerivAt_p hq h1 (neg_le_neg hy'.2)).comp t hy.neg
  convert (hxx.mul (hyy.pow 3)).add (hnx.mul (hny.pow 3)) using 1
  all_goals first | rfl | (simp only [Function.comp_apply, Pi.neg_apply]; ring)

/-- Vanishing of the derivative along the second curve of Part IV. -/
theorem stationary (hq : 0 < q) (h1 : q < 1) :
    p q 1 * p q (-1/2)^3 * D q (-1/2) = p q (-1) * p q (1/2)^3 * D q (1/2) := by
  have hc : HasDerivAt (fun x : ℝ => 4*x^3-3*x) 0 (1/2) := by
    convert (((hasDerivAt_id' (1/2 : ℝ)).pow 3).const_mul 4).sub
      ((hasDerivAt_id' (1/2 : ℝ)).const_mul 3) using 1
    norm_num
  have hd : HasDerivAt (fun x : ℝ => 2*x^2-1) 2 (1/2) := by
    convert (((hasDerivAt_id' (1/2 : ℝ)).pow 2).const_mul 2).sub_const 1 using 1
    norm_num
  have hl := triple_diff hq h1 hc (hasDerivAt_id' (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hr := triple_diff hq h1 (hasDerivAt_const (1/2 : ℝ) (1 : ℝ)) hd
    (by norm_num) (by norm_num)
  have hsame : (fun x => tripleProd q (4*x^3-3*x) x) =ᶠ[𝓝 (1/2 : ℝ)]
      fun x => tripleProd q 1 (2*x^2-1) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 1/2)
      (by norm_num : (1/2 : ℝ) < 1)] with x hx
    exact triple_identity hq h1 hx
  have e := (hl.congr_of_eventuallyEq hsame.symm).unique hr
  norm_num at e ⊢
  linarith

end Torus

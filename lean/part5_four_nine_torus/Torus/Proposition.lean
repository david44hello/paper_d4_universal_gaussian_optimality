-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Matching
public import Torus.Near
public import Torus.Excess
public import Torus.Concentration
public import Torus.QuadraticUniform

/-!
# Stability among all Borel probability measures

A fixed finite cover of small diameter controls the possible diffuse remainder.
After extracting nine large atoms we match them using the finite geometry of
ternary differences. The estimates on positions and masses are simultaneous.
-/
@[expose] public section
noncomputable section
namespace Torus

open MeasureTheory Near Concentration

variable {q B d : ℝ} {μ : Measure Point} [IsProbabilityMeasure μ]

private theorem diagonal_control (hc : QuadraticControl q B d) : 1 ≤ d * residualSelf q B := by
  obtain ⟨l,hl⟩ := hc origin origin
  have hh : near (chord origin (node origin l)) origin origin := ⟨l, le_rfl⟩
  have h := one_le_chord_add_of_near hh
  rw [chord_self, zero_add] at h
  rw [residual_self] at hl
  exact le_trans (one_le_pow₀ h) hl

private theorem collision_control (hp : Quadratic.Valid q B) (hd : 0 < d)
    (hc : QuadraticControl q B d) (hm : 1/9 ≤ collision μ) :
    collision μ ≤ 1/9 + 100*d*excess q μ := by
  have h₁ := mul_le_mul_of_nonneg_right (diagonal_control hc) (sub_nonneg.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (deficit_terms hp.pos hp.lt hp.plane hm).1 hd.le
  linarith only [h₁,h₂,hm]

private theorem far_ten (y : Fin 10 → Point) (hy : Function.Injective y) :
    ∃ i j, i ≠ j ∧ (y i,y j) ∈ FarPairs := by
  by_contra! h
  apply no_ten y
  intro i j hij
  exact by_contradiction fun hn => (h i j hij) ⟨hy.ne hij,hn⟩

private theorem match_positions {c : ℝ} (hc : 0 < c) (hp : Quadratic.Valid q B)
    (hd : 0 < d) (hcontrol : QuadraticControl q B d) (hm : 1/9 ≤ collision μ)
    (x : Fin 9 → Point) (hx : Function.Injective x) (hw : ∀ i, c ≤ μ.real {x i})
    (hg : ∀ i j, i ≠ j → (x i,x j) ∉ FarPairs) :
    ∃ (a : Point) (v : Weights.Variant) (e : Fin 9 ≃ Grid), ∀ i, flat (x i) (code a v (e i)) ≤
      Real.sqrt (d/c^2) * Real.sqrt (excess q μ) := by
  have hnear (i j : Fin 9) (hij : i ≠ j) : near (1/10) (x i) (x j) :=
    by_contradiction fun hn => hg i j hij ⟨hx.ne hij,hn⟩
  obtain ⟨a,v,e,he⟩ := match_nine x hnear
  refine ⟨a,v,e,fun i => ?_⟩
  let t := Real.sqrt (d/c^2) * Real.sqrt (excess q μ)
  have ht : 0 ≤ t := by unfold t; positivity
  apply (flat_le_min _ _).trans
  apply (he i (min t (1/10)) (le_min ht (by norm_num)) (min_le_right _ _) ?_).trans
    (min_le_left _ _)
  by_cases hi : i = 0
  · exact .inl hi
  right
  rcases le_total t (1/10) with h|h
  · rw [min_eq_left h]
    exact near_atoms hp.pos hp.lt hp.plane hm hd hcontrol hc (hw i) (hw 0) (hx.ne hi)
  · rw [min_eq_right h]
    exact hnear i 0 hi

theorem uniform_stability {J : Set ℝ} (hJ : IsCompact J) (hj : J ⊆ Set.Ioo 0 1) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ u ∈ J, ∀ ν : Measure Point, IsProbabilityMeasure ν →
      1/9 ≤ collision ν → excess u ν ≤ ε → Matches ν (excess u ν) K := by
  obtain ⟨N,hN,bin,hmeas,hcover,hbin⟩ := finite_bins
  obtain ⟨d,hd,hcontrol⟩ := Quadratic.uniform hJ hj
  let L := 100*d
  let T := tailConst N * L
  let A := Real.sqrt (d / cutoff N ^ 2)
  let R := Real.sqrt (L + 2*T/9)
  have hL : 0 < L := by unfold L; positivity
  have hT := mul_pos (tailConst_pos hN) hL
  refine ⟨threshold N / L, max T (max A R), div_pos (threshold_pos hN) hL,
    lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  intro u hu ν hν hm hsmall
  obtain ⟨B,hB⟩ := graph_covers hu
  have hp : Quadratic.Valid u B := Quadratic.valid_on_graph hj (u,B) hB
  have hc : QuadraticControl u B d := hcontrol (u,B) hB
  have hδ := (energy_bound ν hp.pos hp.lt hp.plane hm).1
  have he : 0 ≤ L * excess u ν := mul_nonneg hL.le hδ
  have he' : L * excess u ν ≤ threshold N := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp hsmall
  have hcollision := collision_control hp hd hc hm
  have hbad := far_cost hp.pos hp.lt hp.plane hm hd hc
  have hbin' : ∀ i x y, x ∈ bin i → y ∈ bin i → x ≠ y → (x,y) ∈ FarPairs := by
    intro i x y hx hy hxy
    exact ⟨hxy, fun hnear => by linarith [one_le_chord_add_of_near hnear,hbin i x y hx hy]⟩
  obtain ⟨x,hx,hw,hg,htail,hsq⟩ :=
    exists_nine hN ν he he' hcollision FarPairs far_measurable hbad bin hmeas hcover hbin' far_ten
  obtain ⟨a,v,e,hpos⟩ := match_positions (cutoff_pos hN) hp hd hc hm x hx hw hg
  have ht : 1 - (∑ i, ν.real {x i}) ≤ T * excess u ν := by
    simpa only [T, mul_assoc] using htail
  refine ⟨x,a,v,e,hx,fun i => (cutoff_pos hN).trans_le (hw i), ?_,
    ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)⟩
  intro i
  have hw' : |ν.real {x i} - 1/9| ≤ R * Real.sqrt (excess u ν) :=
    Stability.abs_sub_ninth_le (fun j => ν.real {x j}) hδ ht (hsq.trans hcollision) i
  exact ⟨(hpos i).trans (mul_le_mul_of_nonneg_right
      ((le_max_left A R).trans (le_max_right T _)) (Real.sqrt_nonneg _)),
    hw'.trans (mul_le_mul_of_nonneg_right
      ((le_max_right A R).trans (le_max_right T _)) (Real.sqrt_nonneg _))⟩

theorem proposition : Proposition :=
  ⟨fun _ hq h1 μ _ hm => energy_rigidity hq h1 μ hm,
    fun _ hJ hj => uniform_stability hJ hj⟩

end Torus

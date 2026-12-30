-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Torus.Stability

open scoped BigOperators

theorem sum_sq_sub_ninth (w : Fin 9 → ℝ) :
    (∑ i, (w i - 1 / 9) ^ 2) =
      (∑ i, w i ^ 2) - 1 / 9 + (2 / 9) * (1 - ∑ i, w i) := by
  calc
    _ = ∑ i, (w i ^ 2 - (2 / 9) * w i + 1 / 81) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem one_ninth_le_sum_sq (w : Fin 9 → ℝ)
    (hmass : (∑ i, w i) = 1) :
    (1 : ℝ) / 9 ≤ ∑ i, w i ^ 2 := by
  have h : 0 ≤ ∑ i, (w i - 1 / 9) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [sum_sq_sub_ninth, hmass] at h
  linarith only [h]

theorem sum_sq_sub_ninth_le (w : Fin 9 → ℝ) {C K δ : ℝ}
    (hres : 1 - (∑ i, w i) ≤ C * δ)
    (hsq : (∑ i, w i ^ 2) ≤ 1 / 9 + K * δ) :
    (∑ i, (w i - 1 / 9) ^ 2) ≤ (K + 2 * C / 9) * δ := by
  rw [sum_sq_sub_ninth]
  calc
    _ ≤ (1 / 9 + K * δ) - 1 / 9 + (2 / 9) * (C * δ) :=
      add_le_add (sub_le_sub hsq le_rfl)
        (mul_le_mul_of_nonneg_left hres (by norm_num))
    _ = _ := by ring

theorem sq_sub_ninth_le (w : Fin 9 → ℝ) {C K δ : ℝ}
    (hres : 1 - (∑ i, w i) ≤ C * δ)
    (hsq : (∑ i, w i ^ 2) ≤ 1 / 9 + K * δ)
    (i : Fin 9) :
    (w i - 1 / 9) ^ 2 ≤ (K + 2 * C / 9) * δ := by
  calc
    _ ≤ ∑ j, (w j - 1 / 9) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin 9 => (w j - 1 / 9) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := sum_sq_sub_ninth_le w hres hsq

theorem abs_le_sqrt_mul_sqrt_of_sq_le {x A δ : ℝ}
    (hδ : 0 ≤ δ) (h : x ^ 2 ≤ A * δ) :
    |x| ≤ Real.sqrt A * Real.sqrt δ := by
  calc
    |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (A * δ) := Real.sqrt_le_sqrt h
    _ = _ := by
      rw [mul_comm A δ, Real.sqrt_mul hδ, mul_comm (Real.sqrt δ)]

theorem abs_sub_ninth_le (w : Fin 9 → ℝ) {C K δ : ℝ}
    (hδ : 0 ≤ δ)
    (hres : 1 - (∑ i, w i) ≤ C * δ)
    (hsq : (∑ i, w i ^ 2) ≤ 1 / 9 + K * δ)
    (i : Fin 9) :
    |w i - 1 / 9| ≤ Real.sqrt (K + 2 * C / 9) * Real.sqrt δ :=
  abs_le_sqrt_mul_sqrt_of_sq_le hδ (sq_sub_ninth_le w hres hsq i)

theorem one_thirteenth_sum_le_weighted_sum (w r : Fin 9 → ℝ)
    (hw : ∀ i, 1 / 13 ≤ w i)
    (hr : ∀ i, 0 ≤ r i) :
    (1 / 13 : ℝ) * (∑ i, r i) ≤ ∑ i, w i * r i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hw i) (hr i)

theorem weighted_sum_lower_of_exists (w r : Fin 9 → ℝ) {m : ℝ}
    (hw : ∀ i, 1 / 13 ≤ w i)
    (hr : ∀ i, 0 ≤ r i)
    (hcover : ∃ i, m ≤ r i) :
    m / 13 ≤ ∑ i, w i * r i := by
  obtain ⟨i, hi⟩ := hcover
  have hsum : m ≤ ∑ j, r j :=
    hi.trans (Finset.single_le_sum (f := r)
      (fun j _ => hr j) (Finset.mem_univ i))
  calc
    m / 13 = (1 / 13 : ℝ) * m := by ring
    _ ≤ (1 / 13 : ℝ) * (∑ j, r j) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := one_thirteenth_sum_le_weighted_sum w r hw hr

theorem residual_mass_le_of_weighted_sum (w r : Fin 9 → ℝ) {m δ : ℝ}
    (hm : 0 < m)
    (hw : ∀ i, 1 / 13 ≤ w i)
    (hr : ∀ i, 0 ≤ r i)
    (hcover : m * (1 - ∑ i, w i) ≤ ∑ i, r i)
    (henergy : (∑ i, w i * r i) ≤ δ) :
    1 - (∑ i, w i) ≤ (13 / m) * δ := by
  have hweighted := one_thirteenth_sum_le_weighted_sum w r hw hr
  have h : m * (1 - ∑ i, w i) ≤ 13 * δ := by
    linarith only [hcover, hweighted, henergy]
  rw [show (13 / m) * δ = (13 * δ) / m by ring, le_div_iff₀ hm,
    mul_comm _ m]
  exact h

theorem weighted_pair_sq_le_of_quadratic_lower {a b d R c δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hquad : c * d ^ 2 ≤ R)
    (henergy : a * b * R ≤ δ) :
    a * b * d ^ 2 ≤ (1 / c) * δ := by
  rw [show (1 / c) * δ = δ / c by ring, le_div_iff₀ hc]
  calc
    a * b * d ^ 2 * c = a * b * (c * d ^ 2) := by ring
    _ ≤ a * b * R := mul_le_mul_of_nonneg_left hquad (mul_nonneg ha hb)
    _ ≤ δ := henergy

theorem pair_le_sqrt_of_weighted_sq {a b d A δ : ℝ}
    (ha : 1 / 13 ≤ a) (hb : 1 / 13 ≤ b)
    (hδ : 0 ≤ δ)
    (hpair : a * b * d ^ 2 ≤ A * δ) :
    d ≤ 13 * Real.sqrt A * Real.sqrt δ := by
  have ha₀ : 0 ≤ a := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 13) ha
  have hab : (1 / 13 : ℝ) * (1 / 13) ≤ a * b :=
    mul_le_mul ha hb (by norm_num) ha₀
  have hd : (d / 13) ^ 2 ≤ A * δ := by
    calc
      (d / 13) ^ 2 = (1 / 13 : ℝ) * (1 / 13) * d ^ 2 := by ring
      _ ≤ a * b * d ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg d)
      _ ≤ _ := hpair
  have hroot : d / 13 ≤ Real.sqrt A * Real.sqrt δ :=
    (le_abs_self _).trans (abs_le_sqrt_mul_sqrt_of_sq_le hδ hd)
  calc
    d = 13 * (d / 13) := by ring
    _ ≤ 13 * (Real.sqrt A * Real.sqrt δ) :=
      mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ = _ := by ring

section Metric

variable {G : Type*} [AddCommGroup G] [PseudoMetricSpace G]

theorem dist_reference_translate
    (hshift : ∀ a b t : G, dist (a + t) (b + t) = dist a b)
    (x y z u : G) :
    dist x ((y - u) + z) = dist (x - y) (z - u) := by
  have h := hshift (x - y) (z - u) y
  rw [sub_add_cancel, show z - u + y = (y - u) + z by abel] at h
  exact h

theorem exists_translate_of_reference_dist {ι : Type*}
    (hshift : ∀ a b t : G, dist (a + t) (b + t) = dist a b)
    (x z : ι → G) (o : ι) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hpair : ∀ i, i ≠ o → dist (x i - x o) (z i - z o) ≤ ε) :
    ∃ t : G, t + z o = x o ∧ ∀ i, dist (x i) (t + z i) ≤ ε := by
  refine ⟨x o - z o, sub_add_cancel _ _, ?_⟩
  intro i
  by_cases hi : i = o
  · subst i
    rw [sub_add_cancel, dist_self]
    exact hε
  · rw [dist_reference_translate hshift]
    exact hpair i hi

theorem nine_atom_stability
    (hshift : ∀ a b t : G, dist (a + t) (b + t) = dist a b)
    (x z : Fin 9 → G) (o : Fin 9) (w : Fin 9 → ℝ)
    {A C K δ : ℝ}
    (hδ : 0 ≤ δ)
    (hw : ∀ i, 1 / 13 ≤ w i)
    (hres : 1 - (∑ i, w i) ≤ C * δ)
    (hsq : (∑ i, w i ^ 2) ≤ 1 / 9 + K * δ)
    (hpair : ∀ i, i ≠ o →
      w i * w o * dist (x i - x o) (z i - z o) ^ 2 ≤ A * δ) :
    ∃ t : G, t + z o = x o ∧
      ∀ i, dist (x i) (t + z i) ≤ 13 * Real.sqrt A * Real.sqrt δ ∧
        |w i - 1 / 9| ≤ Real.sqrt (K + 2 * C / 9) * Real.sqrt δ := by
  have hd : ∀ i, i ≠ o →
      dist (x i - x o) (z i - z o) ≤
        13 * Real.sqrt A * Real.sqrt δ := by
    intro i hi
    exact pair_le_sqrt_of_weighted_sq (hw i) (hw o) hδ (hpair i hi)
  have hε : 0 ≤ 13 * Real.sqrt A * Real.sqrt δ := by positivity
  obtain ⟨t, ht, hdist⟩ :=
    exists_translate_of_reference_dist hshift x z o hε hd
  exact ⟨t, ht, fun i => ⟨hdist i, abs_sub_ninth_le w hδ hres hsq i⟩⟩

end Metric

def nineOffDiagonalSum (E : Fin 9 → Fin 9 → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, E i j

theorem nine_pair_sum (E : Fin 9 → Fin 9 → ℝ) {d : ℝ}
    (hdiag : ∀ i, E i i = d) :
    (∑ i, ∑ j, E i j) = nineOffDiagonalSum E + 9 * d := by
  unfold nineOffDiagonalSum
  calc
    _ = ∑ i, ((∑ j ∈ Finset.univ.erase i, E i j) + d) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← hdiag i, Finset.sum_erase_add _ (E i) (Finset.mem_univ i)]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num

theorem nine_empirical_diagonal_lower {α : Type*} [DecidableEq α]
    (x : Fin 9 → α) :
    (1 : ℝ) / 9 ≤
      (∑ i, ∑ j, if x i = x j then (1 : ℝ) else 0) / 81 := by
  let E : Fin 9 → Fin 9 → ℝ := fun i j => if x i = x j then 1 else 0
  have hdiag : ∀ i, E i i = 1 := by
    intro i
    simp [E]
  have hnonneg : 0 ≤ nineOffDiagonalSum E := by
    unfold nineOffDiagonalSum
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    change 0 ≤ (if x i = x j then (1 : ℝ) else 0)
    split <;> norm_num
  change (1 : ℝ) / 9 ≤ (∑ i, ∑ j, E i j) / 81
  rw [nine_pair_sum E hdiag]
  linarith only [hnonneg]

theorem nine_energy_gap (E : Fin 9 → Fin 9 → ℝ) {d : ℝ}
    (hdiag : ∀ i, E i i = d) (b : ℝ) :
    (∑ i, ∑ j, E i j) / 81 - (d + 8 * b) / 9 =
      (nineOffDiagonalSum E - 72 * b) / 81 := by
  rw [nine_pair_sum E hdiag]
  ring

theorem nine_off_diagonal_comparison (E : Fin 9 → Fin 9 → ℝ)
    {d b g : ℝ} (hdiag : ∀ i, E i i = d) (hg : 0 < g)
    (henergy : (d + 8 * b) / 9 ≤ (∑ i, ∑ j, E i j) / 81) :
    g * (72 * b) ≤ g * nineOffDiagonalSum E ∧
      (g * nineOffDiagonalSum E = g * (72 * b) ↔
        (∑ i, ∑ j, E i j) / 81 = (d + 8 * b) / 9) := by
  rw [nine_pair_sum E hdiag] at henergy ⊢
  constructor
  · apply mul_le_mul_of_nonneg_left _ hg.le
    linarith only [henergy]
  · constructor
    · intro heq
      have h : nineOffDiagonalSum E = 72 * b :=
        mul_left_cancel₀ hg.ne' heq
      linarith only [h]
    · intro heq
      have h : nineOffDiagonalSum E = 72 * b := by
        linarith only [heq]
      rw [h]

end Torus.Stability

end

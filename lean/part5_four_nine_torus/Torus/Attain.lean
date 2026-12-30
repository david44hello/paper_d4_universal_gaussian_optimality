-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Results

/-!
# Attainment in the Euclidean comparison of Theorem 3

For a congruent cloud the off-diagonal row in any centered ball is bounded
by the full checkerboard sum. The two exact lifts therefore attain the
lower bounds of Theorem 3, even when the mixture energy is infinite.
-/

@[expose] public section
noncomputable section
namespace Torus.Transfer
open Filter MeasureTheory
open scoped ENNReal

/-- Restore the source in a truncated Gaussian row of a congruent cloud,
compare with the complete row, and cancel its unit contribution. -/
theorem gaussian_row_le_of_congruent {X : Cloud} (hc : Congruent X)
    (a : Rate) {s : ℝ} (i : Inside X s) :
    (∑' j : {j : Inside X s // j ≠ i}, gaussian a (X.pt i.val - X.pt j.val.val)) ≤
      latticeEnergy (gaussian a) := by
  have h : (∑' j : Inside X s, gaussian a (X.pt i.val - X.pt j.val)) ≤
      completeRow X a i.val :=
    tsum_comp_le_tsum_of_injective (f := fun j : Inside X s => j.val)
      Subtype.val_injective (fun j => gaussian a (X.pt i.val - X.pt j))
  rw [← singleton_add_tsum_ne (i := i), sub_self, show gaussian a 0 = 1 by simp [gaussian],
    completeRow_congruent hc, ENNReal.add_le_add_iff_left ENNReal.one_ne_top] at h
  exact h

/-- The truncated row bound for every nonnegative mixture on a congruent cloud. -/
theorem mixture_row_le_of_congruent {X : Cloud} (hc : Congruent X)
    (μ : Measure Rate) {s : ℝ} (i : Inside X s) :
    (∑' j : {j : Inside X s // j ≠ i}, mixture μ (X.pt i.val - X.pt j.val.val)) ≤
      latticeEnergy (mixture μ) := by
  rw [mixture_lattice]
  unfold mixture
  rw [← lintegral_tsum (fun j => (measurable_gaussian _).aemeasurable)]
  exact lintegral_mono fun a => gaussian_row_le_of_congruent hc a i

private theorem energy_le_of_rows {X : Cloud} {k : Kernel}
    (h : ∀ (s : ℝ) (i : Inside X s),
      (∑' j : {j : Inside X s // j ≠ i}, k (X.pt i.val - X.pt j.val.val)) ≤
        latticeEnergy k) :
    energy X k ≤ latticeEnergy k := by
  apply liminf_le_of_frequently_le'
  refine (Eventually.of_forall fun s => ?_).frequently
  apply ENNReal.div_le_of_le_mul
  rw [population, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => (h s i).trans_eq (mul_one _).symm

/-- The centered-ball Gaussian energy of any congruent cloud is at most
the checkerboard sum at every positive rate. -/
theorem gaussian_energy_le_of_congruent {X : Cloud} (hc : Congruent X) (a : Rate) :
    energy X (gaussian a) ≤ latticeEnergy (gaussian a) :=
  energy_le_of_rows fun _ i => gaussian_row_le_of_congruent hc a i

/-- The centered-ball upper bound for a congruent cloud needs no finiteness
or nonzero assumption on the mixing measure. -/
theorem mixture_energy_le_of_congruent {X : Cloud} (hc : Congruent X) (μ : Measure Rate) :
    energy X (mixture μ) ≤ latticeEnergy (mixture μ) :=
  energy_le_of_rows fun _ i => mixture_row_le_of_congruent hc μ i

/-- Identity deformation and zero displacements realize every exact list
at any nonnegative tolerance. -/
theorem exactList_admissible {m : ℕ} (p : Fin m → V) {ε : ℝ} (hε : 0 ≤ ε) :
    Admissible m ε (exactList p) := by
  refine ⟨ContinuousLinearMap.id ℝ V, p, fun _ => 0, Equiv.refl _, by simp, ?_,
    fun _ => by simpa using hε, fun _ => (add_zero _).symm⟩
  have hid : ContinuousLinearMap.id ℝ V ∈ orthogonal :=
    ⟨LinearIsometryEquiv.refl ℝ V, rfl⟩
  exact (Metric.infDist_le_dist_of_mem (x := ContinuousLinearMap.id ℝ V) hid).trans
    (by simpa using hε)

/-- For each of nine and four translates, one lift of the projected code
is congruent to the checkerboard and admissible at every positive tolerance. -/
theorem exists_admissible_checkerboard (m : ℕ) (hm : Valid m) :
    ∃ p : Fin m → V, Congruent (exactList p) ∧
      ∀ ε : ℝ, 0 < ε → Admissible m ε (exactList p) := by
  rcases hm with rfl | rfl
  · obtain ⟨p, hp⟩ := nine_projected_code
    exact ⟨p, lift_nine p ⟨origin, (0,0,0), hp⟩, fun _ hε => exactList_admissible p hε.le⟩
  · obtain ⟨p, hp⟩ := four_projected_code
    exact ⟨p, lift_four p ⟨origin, Equiv.refl _, congrFun hp⟩,
      fun _ hε => exactList_admissible p hε.le⟩

/-- Under the small-rate criterion, local comparison and kissing bound,
the common tolerance of Theorem 3 admits a single lifted checkerboard for
each period shape attaining all Gaussian and nonnegative mixture bounds.
The periodic rigidity conclusions retain the hypotheses of Theorem 3. -/
theorem theorem3_attained (G : GTheorem2) (L : LocalTheorem) (K : KissingBound) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m, Valid m →
      (∀ X, Admissible m ε X → (∀ a, Comparison X a) ∧ ∀ μ, MixtureComparison X μ) ∧
      ∃ p : Fin m → V, Congruent (exactList p) ∧ Admissible m ε (exactList p) ∧
        (∀ a, energy (exactList p) (gaussian a) = latticeEnergy (gaussian a)) ∧
        ∀ μ, energy (exactList p) (mixture μ) = latticeEnergy (mixture μ) := by
  obtain ⟨ε, hε, H⟩ := Torus.theorem3 G L K
  refine ⟨ε, hε, fun m hm => ⟨H m hm, ?_⟩⟩
  obtain ⟨p, hc, hp⟩ := exists_admissible_checkerboard m hm
  obtain ⟨hg, hμ⟩ := H m hm (exactList p) (hp ε hε)
  exact ⟨p, hc, hp ε hε,
    fun a => le_antisymm (gaussian_energy_le_of_congruent hc a) (hg a).1,
    fun μ => le_antisymm (mixture_energy_le_of_congruent hc μ) (hμ μ).1⟩

end Torus.Transfer

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Transfer
public import Torus.Reduction
public import Torus.PeriodicPhases

/-!
# Gaussian comparison for exact periods (Part VI.1)

Complete each row by restoring its single omitted occurrence. The resulting
sum can be computed on either the checkerboard torus or, for a congruent
cloud, on the checkerboard itself. All reindexings use nonnegative sums.
-/
@[expose] public section
noncomputable section
namespace Torus.Transfer
open scoped Real ENNReal ComplexConjugate

private def physicalRep (m : ℕ) (t : I4 → ℝ) : V :=
  WithLp.toLp 2 fun i => scale m * t i

private theorem raw_arg (m : ℕ) (u : Phases) (hu : ∀ i, ‖u i‖ = 1) :
    rawPhases m (physicalRep m (fun i => (u i).arg / (2 * π))) = u := by
  funext i
  change cyclePhase (scale m * ((u i).arg / (2 * π)) / scale m) = u i
  rw [mul_div_cancel_left₀ _ (scale_pos m).ne', cyclePhase_arg (hu i)]

/-- Every phase representative is realized by a physical shift. -/
theorem projectPoint_surjective (m : ℕ) : Function.Surjective (projectPoint m) := by
  intro x
  let y := physicalRep m fun i => (x.val i).arg / (2 * π)
  have h : rawPhases m y = x.val := raw_arg m _ x.property.1
  refine ⟨y, ?_⟩
  rcases projectPoint_cases m y with hy | hy
  · exact Subtype.ext (hy.trans h)
  · exact (no_opposite x _ (hy.trans (congrArg Neg.neg h))).elim

theorem exists_projectPoint_list {m : ℕ} (x : Fin m → Point) :
    ∃ p : Fin m → V, projectPoint m ∘ p = x := by
  choose p hp using fun i => projectPoint_surjective m (x i)
  exact ⟨p, funext hp⟩

private theorem raw_sub (m : ℕ) (x y : V) :
    rawPhases m (x - y) = fun i => rawPhases m x i * conj (rawPhases m y i) := by
  funext i
  simp only [rawPhases, cyclePhase, PiLp.sub_apply, sub_div, mul_sub, Complex.ofReal_sub,
    sub_mul]
  simp only [sub_eq_add_neg, Complex.exp_add, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]

private def relArg (x y : Point) : I4 → ℝ := fun i => (rel y x i).arg / (2 * π)

/-- The branch choices of all arguments, together with the common sign of
each point, change the difference by a single reciprocal period. -/
private theorem sub_rep (m : ℕ) (x y : V) :
    ∃ z : Period, x - y =
      physicalRep m (relArg (projectPoint m x) (projectPoint m y)) + gamma m z := by
  rw [← projectPoint_eq_iff, projectPoint_raw_iff, raw_sub]
  unfold relArg
  rw [raw_arg _ _ (rel_norm _ _)]
  rcases projectPoint_cases m x with hx | hx <;>
    rcases projectPoint_cases m y with hy | hy <;>
    simp [funext_iff, rel, hx, hy]

def periodicRate (m : ℕ) (a : Rate) : ℝ := a.val * scale m ^ 2

theorem periodicRate_pos (m : ℕ) (a : Rate) : 0 < periodicRate m a :=
  mul_pos a.property (sq_pos_of_pos (scale_pos m))

private theorem gaussian_coset (m : ℕ) (a : Rate) (t : I4 → ℝ) (b : Bool) (k : IntVec) :
    gaussian a (physicalRep m t + gamma m (cosetPoint (b, k))) =
      ENNReal.ofReal (Real.exp (-periodicRate m a *
        ∑ i, (t i + (if b then 1 / 2 else 0) + k i) ^ 2)) := by
  have hn : ‖physicalRep m t + gamma m (cosetPoint (b, k))‖ ^ 2 =
      scale m ^ 2 * ∑ i, (t i + (if b then 1 / 2 else 0) + k i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [physicalRep, gamma, cosetPoint, embed, offset, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  rw [gaussian, hn, periodicRate, ← mul_assoc, neg_mul]

private theorem coset_sum (m : ℕ) (a : Rate) (t : I4 → ℝ) (b : Bool) :
    (∑' k : IntVec, gaussian a (physicalRep m t + gamma m (cosetPoint (b, k)))) =
      ENNReal.ofReal (∑' k : IntVec, Real.exp (-periodicRate m a *
        ∑ i, (t i + (if b then 1 / 2 else 0) + k i) ^ 2)) := by
  simp_rw [gaussian_coset]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
    (hasSum_gaussian_four (periodicRate_pos m a)
      (fun i => t i + (if b then 1 / 2 else 0))).summable).symm

/-- A full sum over relative period labels is the periodized Gaussian,
with the squared scale absorbed into its rate. -/
theorem gaussian_period (m : ℕ) (a : Rate) (x y : V) :
    (∑' z : Period, gaussian a (x - (y + gamma m z))) =
      ENNReal.ofReal (Torus.V (periodicRate m a) (projectPoint m x) (projectPoint m y)) := by
  let t := relArg (projectPoint m x) (projectPoint m y)
  obtain ⟨w, hw⟩ := sub_rep m x y
  calc
    _ = ∑' z : Period, gaussian a (physicalRep m t + gamma m z) := by
      rw [← (Equiv.subLeft w).tsum_eq (fun z => gaussian a (physicalRep m t + gamma m z))]
      refine tsum_congr fun z => ?_
      rw [Equiv.subLeft_apply, sub_add_eq_sub_sub, hw, add_sub_assoc]
      have hg : gamma m w - gamma m z = gamma m (w - z) := by simp [gamma, smul_sub]
      rw [hg]
    _ = _ := by
      rw [← cosetEquiv.tsum_eq, tsum_prod', tsum_fintype, Fintype.sum_bool, add_comm]
      simp only [cosetEquiv, Equiv.ofBijective_apply, coset_sum, Bool.false_eq_true, ite_false,
        ite_true, add_zero, Torus.V, t, relArg]
      rw [ENNReal.ofReal_add (tsum_nonneg fun _ => (Real.exp_pos _).le)
        (tsum_nonneg fun _ => (Real.exp_pos _).le)]

/-- Include the source itself, even when there are other coincident points. -/
def completeRow (X : Cloud) (a : Rate) (s : X.Index) : ℝ≥0∞ :=
  ∑' j : X.Index, gaussian a (X.pt s - X.pt j)

private def rowEquiv (m : ℕ) : (Σ i : Fin m, {l : Label m // l ≠ (i, 0)}) ≃ Edge m where
  toFun r := ⟨r.1, r.2.val.1, r.2.val.2, r.2.property.symm⟩
  invFun e := ⟨e.src, ⟨(e.dst, e.shift), e.ne.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem gaussian_origin (a : Rate) : gaussian a 0 = 1 := by simp [gaussian]

theorem rowTotal_add_self {m : ℕ} (p : Fin m → V) (a : Rate) :
    rowTotal p (gaussian a) + m =
      ∑ i : Fin m, completeRow (exactList p) a (i, 0) := by
  have hm : (m : ℝ≥0∞) = ∑ _i : Fin m, (1 : ℝ≥0∞) := by simp
  rw [rowTotal, ← (rowEquiv m).tsum_eq, tsum_sigma', tsum_fintype, hm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ∑' l : Label m, gaussian a ((p i + gamma m 0) - (p l.1 + gamma m l.2))
  rw [← singleton_add_tsum_ne (i := ((i, 0) : Label m)), sub_self,
    gaussian_origin, add_comm]
  congr 1
  refine tsum_congr fun l => ?_
  change gaussian a (p i - (p l.val.1 + gamma m l.val.2)) =
    gaussian a ((p i + gamma m 0) - (p l.val.1 + gamma m l.val.2))
  simp [gamma]

private theorem exact_completeRow {m : ℕ} (p : Fin m → V) (a : Rate) (i : Fin m) :
    completeRow (exactList p) a (i, 0) =
      ∑ j : Fin m, ENNReal.ofReal
        (Torus.V (periodicRate m a) (projectPoint m (p i)) (projectPoint m (p j))) := by
  change (∑' l : Fin m × Period, gaussian a ((p i + gamma m 0) - (p l.1 + gamma m l.2))) = _
  rw [tsum_prod', tsum_fintype, show gamma m 0 = 0 by simp [gamma], add_zero]
  exact Finset.sum_congr rfl fun j _ => gaussian_period m a (p i) (p j)

private theorem torus_nonneg (b : ℝ) (x y : Point) : 0 ≤ Torus.V b x y := by
  unfold Torus.V
  exact add_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)
    (tsum_nonneg fun _ => (Real.exp_pos _).le)

private theorem ordered_nonneg (m : ℕ) (b : ℝ) (x : Fin m → Point) :
    0 ≤ ordered m b x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => torus_nonneg _ _ _

private theorem full_torus_sum (m : ℕ) (b : ℝ) (x : Fin m → Point) :
    (∑ i, ∑ j, ENNReal.ofReal (Torus.V b (x i) (x j))) =
      ENNReal.ofReal (ordered m b x + m * Torus.V b origin origin) := by
  have hs (u : Point) : Torus.V b u u = Torus.V b origin origin := by
    simp only [Torus.V, rel_self]
  have hd : (m : ℝ) * Torus.V b origin origin =
      ∑ _i : Fin m, Torus.V b origin origin := by simp
  have h : ordered m b x + m * Torus.V b origin origin =
      ∑ i, ∑ j, Torus.V b (x i) (x j) := by
    rw [ordered, hd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hs (x i)]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  rw [h, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => torus_nonneg _ _ _)]
  exact Finset.sum_congr rfl fun _ _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ => torus_nonneg _ _ _)).symm

/-- The exact-period energy formula with the `m` self-interactions restored.
The diagonal contribution on the torus is independent of the shifts. -/
theorem rowTotal_period {m : ℕ} (p : Fin m → V) (a : Rate) :
    rowTotal p (gaussian a) + m =
      ENNReal.ofReal (ordered m (periodicRate m a) (projectPoint m ∘ p) +
        m * Torus.V (periodicRate m a) origin origin) := by
  rw [rowTotal_add_self, ← full_torus_sum]
  exact Finset.sum_congr rfl fun i _ => exact_completeRow p a i

/-- Comparison of two physical lists is equivalent to comparison of their
ordered off-diagonal torus sums, also in the presence of collisions. -/
theorem rowTotal_le_iff {m : ℕ} (p q : Fin m → V) (a : Rate) :
    rowTotal p (gaussian a) ≤ rowTotal q (gaussian a) ↔
      ordered m (periodicRate m a) (projectPoint m ∘ p) ≤
      ordered m (periodicRate m a) (projectPoint m ∘ q) := by
  rw [← ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top m), rowTotal_period, rowTotal_period,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (ordered_nonneg _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (torus_nonneg _ _ _))), add_le_add_iff_right]

/-! ## Complete checkerboard rows -/

/-- Reindex a checkerboard row by displacement from its source. -/
private def checkerDiff (v : Checker) : Checker ≃ Checker where
  toFun w := ⟨v.val - w.val, by
    simpa [Finset.sum_sub_distrib] using v.property.sub w.property⟩
  invFun w := ⟨v.val - w.val, by
    simpa [Finset.sum_sub_distrib] using v.property.sub w.property⟩
  left_inv w := Subtype.ext (sub_sub_cancel v.val w.val)
  right_inv w := Subtype.ext (sub_sub_cancel v.val w.val)

private theorem checker_complete (a : Rate) :
    (∑' v : Checker, gaussian a (checkerPoint v)) = 1 + latticeEnergy (gaussian a) := by
  let o : Checker := ⟨0, by simp⟩
  let e : NonzeroChecker ≃ {v : Checker // v ≠ o} :=
    Equiv.subtypeEquivRight (fun v =>
      not_congr (show v = o ↔ v.val = o.val from Subtype.ext_iff).symm)
  have ho : checkerPoint o = 0 := by ext i; simp [checkerPoint, o, embed]
  rw [← singleton_add_tsum_ne (i := o), ho, gaussian_origin]
  exact congrArg (1 + ·) (e.tsum_eq (fun v => gaussian a (checkerPoint v.val))).symm

theorem completeRow_congruent {X : Cloud} (hc : Congruent X) (a : Rate) (s : X.Index) :
    completeRow X a s = 1 + latticeEnergy (gaussian a) := by
  obtain ⟨Q, t, e, he⟩ := hc
  obtain ⟨v, rfl⟩ := e.surjective s
  rw [completeRow, ← e.tsum_eq, ← checker_complete,
    ← (checkerDiff v).tsum_eq (fun w => gaussian a (checkerPoint w))]
  refine tsum_congr fun w => ?_
  have hd : checkerPoint (checkerDiff v w) = checkerPoint v - checkerPoint w :=
    embed_sub _ _
  rw [he, he, add_sub_add_left_eq_sub, ← map_sub, hd, gaussian, gaussian, Q.norm_map]

/-- Every congruent exact list attains the checkerboard energy. -/
theorem rowTotal_congruent {m : ℕ} {p : Fin m → V} (hc : Congruent (exactList p)) (a : Rate) :
    rowTotal p (gaussian a) = m * latticeEnergy (gaussian a) := by
  apply (ENNReal.add_left_inj (ENNReal.natCast_ne_top m)).mp
  rw [rowTotal_add_self]
  calc
    _ = ∑ _i : Fin m, (1 + latticeEnergy (gaussian a)) :=
      Finset.sum_congr rfl fun i _ => completeRow_congruent hc a (i, 0)
    _ = _ := by simp [add_comm]

/-! ## Attainment and rigidity -/

/-- The ternary code itself can be realized at the prescribed physical scale. -/
theorem nine_projected_code :
    ∃ p : Fin 9 → V, Set.range (projectPoint 9 ∘ p) = Set.range (code origin (0,0,0)) := by
  obtain ⟨x, hx⟩ := nine_attained origin (0,0,0)
  obtain ⟨p, hp⟩ := exists_projectPoint_list x
  exact ⟨p, hp ▸ hx⟩

theorem four_projected_code :
    ∃ p : Fin 4 → V, projectPoint 4 ∘ p = fourTranslate origin :=
  exists_projectPoint_list (fourTranslate origin)

private theorem comparison_of_minimizers {m : ℕ} {P : (Fin m → Point) → Prop}
    (minimizers : ∀ b : ℝ, 0 < b → ∀ x, (∀ y, ordered m b x ≤ ordered m b y) ↔ P x)
    (exampleList : ∃ p : Fin m → V, P (projectPoint m ∘ p))
    (lift : ∀ p : Fin m → V, P (projectPoint m ∘ p) → Congruent (exactList p)) :
    ExactComparison m := by
  obtain ⟨q, hq⟩ := exampleList
  intro p a
  have h := minimizers _ (periodicRate_pos m a)
  have hmin := (h _).mpr hq
  rw [← rowTotal_congruent (lift q hq) a]
  constructor
  · exact (rowTotal_le_iff q p a).mpr (hmin _)
  · intro he
    apply lift p
    apply (h _).mp
    exact fun y => ((rowTotal_le_iff p q a).mp he.le).trans (hmin y)

theorem exactComparison_nine (H : Theorem1)
    (lift9 : ∀ p : Fin 9 → V, IsNineTranslate (projectPoint 9 ∘ p) → Congruent (exactList p)) :
    ExactComparison 9 := by
  obtain ⟨q, hq⟩ := nine_projected_code
  exact comparison_of_minimizers (P := IsNineTranslate)
    (fun b hb x => ((H b hb).1 x).2.2) ⟨q, origin, (0,0,0), hq⟩ lift9

theorem exactComparison_four (H : Theorem1)
    (lift4 : ∀ p : Fin 4 → V, IsFourTranslate (projectPoint 4 ∘ p) → Congruent (exactList p)) :
    ExactComparison 4 := by
  obtain ⟨q, hq⟩ := four_projected_code
  exact comparison_of_minimizers (P := IsFourTranslate)
    (fun b hb => (H b hb).2.2) ⟨q, origin, Equiv.refl _, congrFun hq⟩ lift4

end Torus.Transfer

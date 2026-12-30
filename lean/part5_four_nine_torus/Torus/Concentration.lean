-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Chebyshev
public import Torus.Energy

/-!
# Concentration on nine atoms

A finite cover controls the total mass of points with small singleton mass.
The collision bound then forces at least nine large atoms. The obstruction on
ten points controls all remaining mass, including any nonatomic part.
-/
@[expose] public section
noncomputable section
namespace Torus.Concentration

open MeasureTheory

def cutoff (N : ℕ) : ℝ := 1 / (1000 * (N : ℝ))
def threshold (N : ℕ) : ℝ := min (1 / 1000) (cutoff N ^ 2 / 2)
def tailConst (N : ℕ) : ℝ := 2 / cutoff N

theorem cutoff_pos {N : ℕ} (hN : 0 < N) : 0 < cutoff N := by
  unfold cutoff
  positivity

theorem threshold_pos {N : ℕ} (hN : 0 < N) : 0 < threshold N := by
  have hc := cutoff_pos hN
  unfold threshold
  positivity

theorem tailConst_pos {N : ℕ} (hN : 0 < N) : 0 < tailConst N := by
  exact div_pos (by norm_num) (cutoff_pos hN)

private theorem range_mass {α ι : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype ι] (ν : Measure α) [IsFiniteMeasure ν] {x : ι → α} (hx : Function.Injective x) :
    ν.real (Set.range x) = ∑ i, ν.real {x i} := by
  rw [Set.range_eq_iUnion]
  refine measureReal_iUnion_fintype ?_ ?_
  · exact fun _ _ hij => Set.disjoint_singleton.mpr (hx.ne hij)
  · exact fun _ => measurableSet_singleton _

variable {μ : Measure Point} [IsProbabilityMeasure μ]

/-- The diagonal contains the disjoint squares of any finite list of distinct atoms. -/
theorem sum_sq_le_collision {ι : Type} [Fintype ι] {x : ι → Point}
    (hx : Function.Injective x) : (∑ i, μ.real {x i} ^ 2) ≤ collision μ := by
  let p (i : ι) := (x i, x i)
  have hp : Function.Injective p := fun _ _ h => hx (congrArg Prod.fst h)
  calc
    _ = ∑ i, (μ.prod μ).real {p i} := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, ← measureReal_prod_prod, Set.singleton_prod_singleton]
    _ = (μ.prod μ).real (Set.range p) := (range_mass _ hp).symm
    _ ≤ collision μ := by
      refine measureReal_mono ?_
      rintro _ ⟨i, rfl⟩
      rfl

/-- If every point of a measurable set has at least mass c of partners in D,
then the product measure of D is at least c times the mass of the set. -/
private theorem section_bound {s : Set Point} {D : Set (Point × Point)} {c : ℝ}
    (hc : 0 ≤ c) (hs : MeasurableSet s) (hD : MeasurableSet D)
    (h : ∀ x ∈ s, c ≤ μ.real (Prod.mk x ⁻¹' D)) :
    c * μ.real s ≤ (μ.prod μ).real D := by
  have aux : ENNReal.ofReal c * μ s ≤ μ.prod μ D := by
    rw [Measure.prod_apply hD, ← lintegral_indicator_const hs]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_of_le_toReal (h x hx)
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono (measure_ne_top _ _) aux

/-- A bin consisting of light points has mass at most twice the cutoff.
Otherwise each point sees at least the cutoff in distinct partners in that bin. -/
private theorem light_bin {s : Set Point} {D : Set (Point × Point)} {c : ℝ}
    (hc : 0 < c) (hs : MeasurableSet s) (hD : MeasurableSet D)
    (hbad : (μ.prod μ).real D < c ^ 2)
    (hlight : ∀ x ∈ s, μ.real {x} < c)
    (hpair : ∀ x y, x ∈ s → y ∈ s → x ≠ y → (x, y) ∈ D) :
    μ.real s ≤ 2 * c := by
  by_contra! hlarge
  have h : ∀ x ∈ s, c ≤ μ.real (Prod.mk x ⁻¹' D) := by
    intro x hx
    have hsub : s ⊆ {x} ∪ (Prod.mk x ⁻¹' D) := by
      intro y hy
      by_cases hxy : x = y
      · exact Or.inl hxy.symm
      · exact Or.inr (hpair x y hx hy hxy)
    have hmass := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith only [hlarge, hmass, hlight x hx]
  have hb := (section_bound hc.le hs hD h).trans_lt hbad
  nlinarith only [hc, hlarge, hb]

/-- The cover need not be a partition. Summing over the light part of each bin
costs only twice the cutoff per bin. -/
private theorem heavy_mass {N : ℕ} (hN : 0 < N)
    {D : Set (Point × Point)} (hD : MeasurableSet D)
    (hbad : (μ.prod μ).real D < cutoff N ^ 2)
    (bin : Fin N → Set Point) (hmeas : ∀ i, MeasurableSet (bin i))
    (hcover : ∀ x, ∃ i, x ∈ bin i)
    (hbin : ∀ i x y, x ∈ bin i → y ∈ bin i → x ≠ y → (x, y) ∈ D)
    (hH : MeasurableSet {x : Point | cutoff N ≤ μ.real {x}}) :
    99 / 100 ≤ μ.real {x : Point | cutoff N ≤ μ.real {x}} := by
  let H := {x : Point | cutoff N ≤ μ.real {x}}
  let s (i : Fin N) := bin i ∩ Hᶜ
  have hsub : Hᶜ ⊆ ⋃ i, s i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
  have hsum : μ.real Hᶜ ≤ 1 / 500 := by
    calc
      _ ≤ μ.real (⋃ i, s i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (s i) := measureReal_iUnion_fintype_le s
      _ ≤ ∑ _i : Fin N, 2 * cutoff N := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact light_bin (cutoff_pos hN) ((hmeas i).inter hH.compl) hD hbad
          (fun _ hx => lt_of_not_ge hx.2) (fun x y hx hy => hbin i x y hx.1 hy.1)
      _ = 1 / 500 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cutoff]
        have hn : (N : ℝ) ≠ 0 := by positivity
        field_simp
        ring
  rw [probReal_compl_eq_one_sub hH] at hsum
  linarith only [hsum]

/-- Cauchy-Schwarz rules out carrying this much mass on at most eight points. -/
private theorem nine_of_mass {s : Set Point} [Fintype s]
    {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 1000)
    (hcoll : collision μ ≤ 1 / 9 + e) (hmass : 99 / 100 ≤ μ.real s) :
    9 ≤ Fintype.card s := by
  let x (a : s) : Point := a.val
  have hx : Function.Injective x := Subtype.val_injective
  have hr : Set.range x = s := Subtype.range_val
  have hs : 99 / 100 ≤ ∑ a, μ.real {x a} := by
    rw [← range_mass μ hx, hr]
    exact hmass
  by_contra! hcard
  have h8 : (Fintype.card s : ℝ) ≤ 8 := by exact_mod_cast (show Fintype.card s ≤ 8 by omega)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => μ.real {x a})
  rw [Finset.card_univ] at hcs
  have hu : (∑ a, μ.real {x a}) ^ 2 ≤ 8 * (1 / 9 + e) := by
    calc
      _ ≤ (Fintype.card s : ℝ) * (1 / 9 + e) := hcs.trans
        (mul_le_mul_of_nonneg_left ((sum_sq_le_collision hx).trans hcoll) (Nat.cast_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 (add_nonneg (by norm_num) he)
  nlinarith only [hs, hu, hsmall]

/-- A bad ordered pair cannot consist of two heavy points. -/
private theorem heavy_good {D : Set (Point × Point)} {c : ℝ} (hc : 0 < c)
    (hbad : (μ.prod μ).real D < c ^ 2) {x y : Point}
    (hx : c ≤ μ.real {x}) (hy : c ≤ μ.real {y}) : (x, y) ∉ D := by
  intro hxy
  apply hbad.not_ge
  calc
    c ^ 2 ≤ μ.real {x} * μ.real {y} := by
      rw [sq]
      exact mul_le_mul hx hy hc.le measureReal_nonneg
    _ = (μ.prod μ).real ({x} ×ˢ {y}) := (measureReal_prod_prod _ _).symm
    _ ≤ (μ.prod μ).real D := by
      rw [Set.singleton_prod_singleton]
      exact measureReal_mono (Set.singleton_subset_iff.mpr hxy)

/-- Adjoining a tenth point produces a bad pair involving the new point.
The two possible orders must both be retained. -/
private theorem outside_partner {D : Set (Point × Point)} {x : Fin 9 → Point}
    (hx : Function.Injective x) (hgood : ∀ i j, i ≠ j → (x i, x j) ∉ D)
    (hten : ∀ y : Fin 10 → Point, Function.Injective y →
      ∃ i j, i ≠ j ∧ (y i, y j) ∈ D)
    {z : Point} (hz : z ∉ Set.range x) :
    ∃ i, (z, x i) ∈ D ∨ (x i, z) ∈ D := by
  obtain ⟨i, j, hij, h⟩ := hten (Fin.cons z x) (Fin.cons_injective_of_injective hz hx)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact ⟨j, Or.inl (by simpa using h)⟩
  | succ i =>
    cases j using Fin.cases with
    | zero => exact ⟨i, Or.inr (by simpa using h)⟩
    | succ j => exact (hgood i j (fun he => hij (congrArg Fin.succ he)) (by simpa using h)).elim

/-- Use a section of the symmetrized relation at every outside point. Each
section contains a heavy atom, and symmetrization costs at most a factor two. -/
private theorem tail_bound {D : Set (Point × Point)} {x : Fin 9 → Point} {c e : ℝ}
    (hc : 0 < c) (hD : MeasurableSet D) (hbad : (μ.prod μ).real D ≤ e)
    (hx : Function.Injective x) (hw : ∀ i, c ≤ μ.real {x i})
    (hgood : ∀ i j, i ≠ j → (x i, x j) ∉ D)
    (hten : ∀ y : Fin 10 → Point, Function.Injective y →
      ∃ i j, i ≠ j ∧ (y i, y j) ∈ D) :
    1 - (∑ i, μ.real {x i}) ≤ 2 / c * e := by
  let R := D ∪ Prod.swap ⁻¹' D
  have hR : MeasurableSet R := hD.union (measurable_swap hD)
  have hswap : (μ.prod μ).real (Prod.swap ⁻¹' D) = (μ.prod μ).real D := by
    rw [← map_measureReal_apply measurable_swap hD, Measure.prod_swap]
  have hRle : (μ.prod μ).real R ≤ 2 * e := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hswap, two_mul]
    exact add_le_add hbad hbad
  have hs := (Set.finite_range x).measurableSet
  rw [← range_mass μ hx, ← probReal_compl_eq_one_sub hs,
    div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  refine (section_bound hc.le hs.compl hR ?_).trans hRle
  intro z hz
  obtain ⟨i, hi⟩ := outside_partner hx hgood hten hz
  exact (hw i).trans (measureReal_mono (Set.singleton_subset_iff.mpr hi))

/-- Quantitative concentration with constants uniform in the probability
measure, the bad relation and all covers of a fixed size. -/
theorem exists_nine {N : ℕ} (hN : 0 < N)
    (μ : Measure Point) [IsProbabilityMeasure μ] {e : ℝ}
    (he : 0 ≤ e) (hsmall : e ≤ threshold N)
    (hcoll : collision μ ≤ 1 / 9 + e)
    (D : Set (Point × Point)) (hD : MeasurableSet D) (hbad : (μ.prod μ).real D ≤ e)
    (bin : Fin N → Set Point) (hmeas : ∀ i, MeasurableSet (bin i))
    (hcover : ∀ x, ∃ i, x ∈ bin i)
    (hbin : ∀ i x y, x ∈ bin i → y ∈ bin i → x ≠ y → (x, y) ∈ D)
    (hten : ∀ y : Fin 10 → Point, Function.Injective y →
      ∃ i j, i ≠ j ∧ (y i, y j) ∈ D) :
    ∃ x : Fin 9 → Point, Function.Injective x ∧
      (∀ i, cutoff N ≤ μ.real {x i}) ∧
      (∀ i j, i ≠ j → (x i, x j) ∉ D) ∧
      1 - (∑ i, μ.real {x i}) ≤ tailConst N * e ∧
      (∑ i, μ.real {x i} ^ 2) ≤ collision μ := by
  have hc := cutoff_pos hN
  obtain ⟨he₁, he₂⟩ := le_min_iff.mp hsmall
  have hb : (μ.prod μ).real D < cutoff N ^ 2 :=
    (hbad.trans he₂).trans_lt (half_lt_self (sq_pos_of_pos hc))
  let H := {x : Point | cutoff N ≤ μ.real {x}}
  have h9 : (9 : ℕ) ≤ H.encard := by
    by_contra! h
    have hf := Set.finite_of_encard_le_coe h.le
    let : Fintype H := hf.fintype
    have hm := heavy_mass hN hD hb bin hmeas hcover hbin hf.measurableSet
    have hn : 9 ≤ Fintype.card H := nine_of_mass he he₁ hcoll hm
    rw [← Set.coe_fintypeCard H] at h
    exact hn.not_gt (by exact_mod_cast h)
  obtain ⟨x, hw, hx⟩ := (Set.le_encard_iff_exists_fin_injective H 9).mp h9
  have hgood : ∀ i j, i ≠ j → (x i, x j) ∉ D :=
    fun i j _ => heavy_good hc hb (hw i) (hw j)
  exact ⟨x, hx, hw, hgood, tail_bound hc hD hbad hx hw hgood hten, sum_sq_le_collision hx⟩

end Torus.Concentration

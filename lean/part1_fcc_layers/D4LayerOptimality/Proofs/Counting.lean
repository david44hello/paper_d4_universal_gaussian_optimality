-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Defs.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open scoped Real ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Basic Euclidean geometry of `embedLayer`, `D3`, and `FCCStack` -/

lemma embedLayer_apply_castSucc (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) (i : Fin 3) :
    embedLayer x z i.castSucc = x i := by
  simp [embedLayer]

lemma embedLayer_apply_last (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    embedLayer x z (Fin.last 3) = z := by
  change Fin.snoc (α := fun _ => ℝ) (fun i : Fin 3 => x i) z (Fin.last 3) = z
  exact Fin.snoc_last _ _

lemma embedLayer_sub (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (z₁ z₂ : ℝ) :
    embedLayer x₁ z₁ - embedLayer x₂ z₂ = embedLayer (x₁ - x₂) (z₁ - z₂) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change embedLayer x₁ z₁ (Fin.last 3) - embedLayer x₂ z₂ (Fin.last 3) =
      embedLayer (x₁ - x₂) (z₁ - z₂) (Fin.last 3)
    simp only [embedLayer_apply_last]
  · intro j
    change embedLayer x₁ z₁ j.castSucc - embedLayer x₂ z₂ j.castSucc =
      embedLayer (x₁ - x₂) (z₁ - z₂) j.castSucc
    simp only [embedLayer_apply_castSucc, PiLp.sub_apply]

lemma embedLayer_inj {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} {z₁ z₂ : ℝ}
    (h : embedLayer x₁ z₁ = embedLayer x₂ z₂) : x₁ = x₂ ∧ z₁ = z₂ := by
  constructor
  · ext i
    have hi := congr_arg (fun p : EuclideanSpace ℝ (Fin 4) => p i.castSucc) h
    simpa only [embedLayer_apply_castSucc] using hi
  · have hl := congr_arg (fun p : EuclideanSpace ℝ (Fin 4) => p (Fin.last 3)) h
    simpa only [embedLayer_apply_last] using hl

lemma embedLayer_norm_sq (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    ‖embedLayer x z‖ ^ 2 = ‖x‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [embedLayer_apply_castSucc, embedLayer_apply_last, Real.norm_eq_abs, sq_abs]

lemma toEuclid3_injective : Function.Injective toEuclid3 := by
  intro u v h
  ext i
  have hi := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) => p i) h
  simpa [toEuclid3] using hi

lemma toEuclid4_injective : Function.Injective toEuclid4 := by
  intro u v h
  ext i
  have hi := congr_arg (fun p : EuclideanSpace ℝ (Fin 4) => p i) h
  simpa [toEuclid4] using hi

lemma FCCStack.layerSet_disjoint (S : FCCStack) {j₁ j₂ : ℤ} (h : j₁ ≠ j₂) :
    Disjoint (S.layerSet j₁) (S.layerSet j₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨v₁, _, rfl⟩ ⟨v₂, _, hp⟩
  have hz : S.z j₁ = S.z j₂ := (embedLayer_inj hp).2
  exact h (S.z_strictMono.injective hz)

lemma intCast_tendsto_atBot : Tendsto (fun j : ℤ => (j : ℝ)) atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro b
  refine ⟨⌊b⌋, fun j hj => ?_⟩
  have h1 : (j : ℝ) ≤ (⌊b⌋ : ℝ) := Int.cast_le.mpr hj
  linarith [Int.floor_le b]

lemma FCCStack.z_tendsto_atTop (S : FCCStack) : Tendsto S.z atTop atTop := by
  have h1 : Tendsto (fun j : ℤ => (S.z j / (j : ℝ)) * (j : ℝ)) atTop atTop :=
    S.z_asymptotic_top.pos_mul_atTop zero_lt_one tendsto_intCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with j hj
  have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hj)
  exact div_mul_cancel₀ _ hj'

lemma FCCStack.z_tendsto_atBot (S : FCCStack) : Tendsto S.z atBot atBot := by
  have h1 : Tendsto (fun j : ℤ => (S.z j / (j : ℝ)) * (j : ℝ)) atBot atBot :=
    S.z_asymptotic_bot.pos_mul_atBot zero_lt_one intCast_tendsto_atBot
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with j hj
  have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt hj)
  exact div_mul_cancel₀ _ hj'

lemma FCCStack.activeLayers_finite (S : FCCStack) (T : ℝ) :
    ({ j : ℤ | |S.z j| ≤ T }).Finite := by
  obtain ⟨J₁, hJ₁⟩ := (S.z_tendsto_atTop.eventually_gt_atTop T).exists_forall_of_atTop
  obtain ⟨J₂, hJ₂⟩ := (S.z_tendsto_atBot.eventually_lt_atBot (-T)).exists_forall_of_atBot
  refine (Set.finite_Icc J₂ J₁).subset ?_
  intro j hj
  rw [Set.mem_ofPred_eq, abs_le] at hj
  constructor
  · by_contra hlt
    push Not at hlt
    have := hJ₂ j hlt.le
    linarith
  · by_contra hgt
    push Not at hgt
    have := hJ₁ j hgt.le
    linarith

lemma int_ball3_finite (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ({ v : Fin 3 → ℤ | ‖O (toEuclid3 v) + b‖ ≤ R }).Finite := by
  let M : ℤ := ⌈R + ‖b‖⌉ + 1
  have hsub : { v : Fin 3 → ℤ | ‖O (toEuclid3 v) + b‖ ≤ R } ⊆
      Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-M) M) := by
    intro v hv i _
    rw [Set.mem_ofPred_eq] at hv
    have hnorm : ‖toEuclid3 v‖ ≤ R + ‖b‖ := by
      have h1 : ‖O (toEuclid3 v)‖ = ‖toEuclid3 v‖ := O.norm_map _
      have h2 : ‖O (toEuclid3 v)‖ ≤ ‖O (toEuclid3 v) + b‖ + ‖b‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (O (toEuclid3 v) + b) b
      linarith
    have hi : |(v i : ℝ)| ≤ ‖toEuclid3 v‖ := by
      simpa [toEuclid3] using PiLp.norm_apply_le (toEuclid3 v) i
    have habs : |(v i : ℝ)| ≤ (M : ℝ) := by
      have hM : R + ‖b‖ ≤ (M : ℝ) := by
        have hceil : R + ‖b‖ ≤ (⌈R + ‖b‖⌉ : ℝ) := Int.le_ceil _
        push_cast [M]
        linarith
      linarith
    rw [abs_le] at habs
    exact ⟨Int.cast_le.mp (by simpa using habs.1), Int.cast_le.mp habs.2⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc (-M) M).subset hsub

lemma FCCStack.layerBall_finite (S : FCCStack) (j : ℤ) (T : ℝ) :
    (S.layerSet j ∩ Metric.closedBall 0 T).Finite := by
  have hsub : S.layerSet j ∩ Metric.closedBall 0 T ⊆
      (fun v : Fin 3 → ℤ => embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j)) ''
        { v : Fin 3 → ℤ | ‖S.O j (toEuclid3 v) + S.b j‖ ≤ T } := by
    rintro p ⟨⟨v, _, rfl⟩, hp⟩
    refine ⟨v, ?_, rfl⟩
    rw [Set.mem_ofPred_eq]
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hT0 : 0 ≤ T := le_trans (norm_nonneg _) hp
    have hsq : ‖S.O j (toEuclid3 v) + S.b j‖ ^ 2 ≤ T ^ 2 := by
      have hnorm := embedLayer_norm_sq (S.O j (toEuclid3 v) + S.b j) (S.z j)
      have hp2 : ‖embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j)‖ ^ 2 ≤ T ^ 2 := by
        nlinarith [norm_nonneg (embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j))]
      nlinarith [sq_nonneg (S.z j)]
    nlinarith [norm_nonneg (S.O j (toEuclid3 v) + S.b j)]
  exact ((int_ball3_finite (S.O j) (S.b j) T).image _).subset hsub

theorem FCCStack.ballPoints_finite (S : FCCStack) (T : ℝ) : (S.ballPoints T).Finite := by
  have hsub : S.ballPoints T ⊆
      ⋃ j ∈ { j : ℤ | |S.z j| ≤ T }, (S.layerSet j ∩ Metric.closedBall 0 T) := by
    rintro p ⟨hp, hball⟩
    rw [FCCStack.points, Set.mem_iUnion] at hp
    rcases hp with ⟨j, hj⟩
    refine Set.mem_biUnion ?_ ⟨hj, hball⟩
    rcases hj with ⟨v, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hT0 : 0 ≤ T := le_trans (norm_nonneg _) hball
    have hsq : (S.z j) ^ 2 ≤ T ^ 2 := by
      have hnorm := embedLayer_norm_sq (S.O j (toEuclid3 v) + S.b j) (S.z j)
      have hb2 : ‖embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j)‖ ^ 2 ≤ T ^ 2 := by
        nlinarith [norm_nonneg (embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j))]
      nlinarith [sq_nonneg ‖S.O j (toEuclid3 v) + S.b j‖]
    rw [Set.mem_ofPred_eq, abs_le]
    constructor <;> nlinarith
  exact ((S.activeLayers_finite T).biUnion fun j _ => S.layerBall_finite j T).subset hsub

/-! ### Volumes of 3-balls and 4-balls -/

lemma volume_real_closedBall_fin3 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) =
      (4 * Real.pi / 3) * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 * Real.sqrt Real.pi / 4 := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    have h2 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h2, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt hpi.le]
  have hcoef : Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = 4 * Real.pi / 3 := by
    rw [hsq, hG]
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [hne]
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num, hcoef]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma volume_real_closedBall_fin4 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) =
      (Real.pi ^ 2 / 2) * r ^ 4 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  have hG : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have h1 : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, pow_mul, Real.sq_sqrt hpi.le]
  have hcoef : Real.sqrt Real.pi ^ 4 / Real.Gamma ((4 : ℝ) / 2 + 1) = Real.pi ^ 2 / 2 := by
    rw [hsq, hG]
  rw [show ((4 : ℕ) : ℝ) / 2 + 1 = (4 : ℝ) / 2 + 1 by norm_num, hcoef]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### 3D FCC layer counting bound via fundamental domain tiling -/

/-- Linear equivalence sending `ℤ³` onto `D₃` with determinant `2`:
`(u₀, u₁, u₂) ↦ (2 u₀ + u₁ + u₂, u₁, u₂)`. -/
noncomputable def d3BasisMap : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap
    { toFun := fun u => WithLp.toLp 2 ![2 * u 0 + u 1 + u 2, u 1, u 2]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by
        ext i; fin_cases i <;> simp <;> ring }
    { toFun := fun v => WithLp.toLp 2 ![(v 0 - v 1 - v 2) / 2, v 1, v 2]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by
        ext i; fin_cases i <;> simp <;> ring }
    (by
      ext u i
      fin_cases i <;> simp <;> ring)
    (by
      ext u i
      fin_cases i <;> simp <;> ring)

lemma d3BasisMap_det : LinearMap.det (d3BasisMap.toLinearMap) = 2 := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e]
  have hmat : LinearMap.toMatrix e e d3BasisMap.toLinearMap =
      !![2, 1, 1; 0, 1, 0; 0, 0, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e, d3BasisMap, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [hmat, Matrix.det_fin_three]
  norm_num

/-- Bijection between `ℤ³` and `D₃`. -/
def d3FromInt (k : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![2 * k 0 + k 1 + k 2, k 1, k 2]

lemma d3FromInt_mem (k : Fin 3 → ℤ) : d3FromInt k ∈ D3 := by
  refine ⟨k 0 + k 1 + k 2, ?_⟩
  simp only [d3FromInt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma d3FromInt_injective : Function.Injective d3FromInt := by
  intro k₁ k₂ h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  simp only [d3FromInt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  ext i
  fin_cases i <;> dsimp <;> omega

lemma d3FromInt_surj {v : Fin 3 → ℤ} (hv : v ∈ D3) : ∃ k, d3FromInt k = v := by
  rcases hv with ⟨m, hm⟩
  refine ⟨![m - v 1 - v 2, v 1, v 2], ?_⟩
  ext i
  fin_cases i
  · change 2 * (m - v 1 - v 2) + v 1 + v 2 = v 0; omega
  · rfl
  · rfl

lemma d3BasisMap_toEuclid3 (k : Fin 3 → ℤ) :
    d3BasisMap (toEuclid3 k) = toEuclid3 (d3FromInt k) := by
  ext i
  fin_cases i <;> simp [d3BasisMap, toEuclid3, d3FromInt]

lemma d3BasisMap_unitCube_norm_le {t : EuclideanSpace ℝ (Fin 3)}
    (ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i < 1) :
    ‖d3BasisMap t‖ ≤ 5 := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have hsq : ‖d3BasisMap t‖ ^ 2 ≤ 25 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [d3BasisMap, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg (d3BasisMap t)]

/-- Fundamental cell in `ℝ³` associated to `k ∈ ℤ³`. -/
noncomputable def d3Cell (k : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  d3BasisMap '' { u : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, (k i : ℝ) ≤ u i ∧ u i < k i + 1 }

lemma d3Cell_measurableSet (k : Fin 3 → ℤ) : MeasurableSet (d3Cell k) := by
  let Q : Set (EuclideanSpace ℝ (Fin 3)) :=
    { u | ∀ i : Fin 3, (k i : ℝ) ≤ u i ∧ u i < k i + 1 }
  have hQ : MeasurableSet Q := by
    have : Q = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin 3 => Set.Ico (k i : ℝ) (k i + 1)) := by
      ext u; simp [Q, Set.mem_pi, Set.mem_Ico]
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  have hcell : d3Cell k = d3BasisMap.symm ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [Set.mem_preimage, LinearEquiv.symm_apply_apply] using hu
    · intro hx
      exact ⟨d3BasisMap.symm x, hx, d3BasisMap.apply_symm_apply x⟩
  rw [hcell]
  exact hQ.preimage d3BasisMap.symm.toContinuousLinearEquiv.continuous.measurable

lemma volume_d3Cell (k : Fin 3 → ℤ) : volume (d3Cell k) = 2 := by
  let Q : Set (EuclideanSpace ℝ (Fin 3)) :=
    { u | ∀ i : Fin 3, (k i : ℝ) ≤ u i ∧ u i < k i + 1 }
  change volume (d3BasisMap.toLinearMap '' Q) = 2
  rw [Measure.addHaar_image_linearMap, d3BasisMap_det]
  have hQ : volume Q = 1 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hpre : Q = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin 3 => Set.Ico (k i : ℝ) (k i + 1)) := by
      ext u
      simp [Q, Set.mem_pi, Set.mem_Ico]
    rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
      Real.volume_pi_Ico]
    simp
  rw [hQ, mul_one]
  norm_num

lemma d3Cell_disjoint {k₁ k₂ : Fin 3 → ℤ} (h : k₁ ≠ k₂) :
    Disjoint (d3Cell k₁) (d3Cell k₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
  have hu : u₁ = u₂ := d3BasisMap.injective hEq.symm
  subst hu
  apply h
  ext i
  have h1 := hu₁ i
  have h2 := hu₂ i
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
  have hi1 : k₁ i < k₂ i + 1 := Int.cast_lt.mp (by exact_mod_cast hlt1)
  have hi2 : k₂ i < k₁ i + 1 := Int.cast_lt.mp (by exact_mod_cast hlt2)
  omega

lemma d3Cell_cover (x : EuclideanSpace ℝ (Fin 3)) : ∃ k : Fin 3 → ℤ, x ∈ d3Cell k := by
  let u := d3BasisMap.symm x
  refine ⟨fun i => ⌊u i⌋, u, ?_, d3BasisMap.apply_symm_apply x⟩
  intro i
  exact ⟨Int.floor_le (u i), Int.lt_floor_add_one (u i)⟩

lemma d3Cell_dist_le {k : Fin 3 → ℤ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ d3Cell k) :
    ‖x - toEuclid3 (d3FromInt k)‖ ≤ 5 := by
  rcases hx with ⟨u, hu, rfl⟩
  rw [← d3BasisMap_toEuclid3, ← map_sub]
  apply d3BasisMap_unitCube_norm_le
  intro i
  have hi := hu i
  simp only [PiLp.sub_apply, toEuclid3]
  exact ⟨by linarith, by linarith⟩

/-- Uniform 3D FCC lattice ball counting bound: for any rotation `O ∈ O(3)`, translation `b ∈ ℝ³`,
and radius `R ≥ 0`,
`| |{v ∈ D₃ : ‖O v + b‖ ≤ R}| - (2π/3) R³ | ≤ 500 (1 + R²)`. -/
theorem d3_ball_count_bounds
    (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    let S := { v : Fin 3 → ℤ | v ∈ D3 ∧ ‖O (toEuclid3 v) + b‖ ≤ R }
    S.Finite ∧ |((S.ncard : ℝ) - (2 * Real.pi / 3) * R ^ 3)| ≤ 500 * (1 + R ^ 2) := by
  intro S
  have hSfin : S.Finite := (int_ball3_finite O b R).subset (fun v hv => hv.2)
  refine ⟨hSfin, ?_⟩
  let K : Set (Fin 3 → ℤ) := { k | ‖O (toEuclid3 (d3FromInt k)) + b‖ ≤ R }
  have hKS : d3FromInt '' K = S := by
    ext v
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨d3FromInt_mem k, hk⟩
    · rintro ⟨hv, hnorm⟩
      rcases d3FromInt_surj hv with ⟨k, rfl⟩
      exact ⟨k, hnorm, rfl⟩
  have hKfin : K.Finite := (hKS ▸ hSfin).of_finite_image d3FromInt_injective.injOn
  have hcard : S.ncard = K.ncard := by
    rw [← hKS, Set.ncard_image_of_injective K d3FromInt_injective]
  rw [hcard]
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => O y + b
  have hfinj : Function.Injective f := fun x y hxy => O.injective (add_right_cancel hxy)
  have hf_mp : MeasurePreserving f volume volume :=
    (measurePreserving_add_right volume b).comp O.measurePreserving
  have hf_meas : ∀ k, MeasurableSet (f '' d3Cell k) := by
    intro k
    have hfeq : f '' d3Cell k = (fun y => O.symm (y - b)) ⁻¹' d3Cell k := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa [f] using hx
      · intro hy; refine ⟨O.symm (y - b), hy, by simp [f]⟩
    rw [hfeq]
    exact (d3Cell_measurableSet k).preimage
      (O.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hf_vol : ∀ k, volume (f '' d3Cell k) = 2 := by
    intro k
    have hpre : f ⁻¹' (f '' d3Cell k) = d3Cell k := Set.preimage_image_eq _ hfinj
    rw [← hf_mp.measure_preimage (hf_meas k).nullMeasurableSet, hpre, volume_d3Cell]
  have hf_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (f '' d3Cell k₁) (f '' d3Cell k₂) :=
    fun k₁ k₂ hne => Set.disjoint_image_of_injective hfinj (d3Cell_disjoint hne)
  have hU_vol : volume (⋃ k ∈ hKfin.toFinset, f '' d3Cell k) = 2 * (K.ncard : ℝ≥0∞) := by
    rw [measure_biUnion_finset (fun k₁ _ k₂ _ hne => hf_disj k₁ k₂ hne) (fun k _ => hf_meas k)]
    simp only [hf_vol, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card K hKfin]
    ring
  have hupper_sub : (⋃ k ∈ hKfin.toFinset, f '' d3Cell k) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 5) := by
    rintro y hy
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset] at hy
    rcases hy with ⟨k, hk, x, hx, rfl⟩
    rw [Set.mem_ofPred_eq] at hk
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiff : f x - f (toEuclid3 (d3FromInt k)) = O (x - toEuclid3 (d3FromInt k)) := by
      simp [f, map_sub]
    have h1 : ‖f x - f (toEuclid3 (d3FromInt k))‖ ≤ 5 := by
      rw [hdiff, O.norm_map]
      exact d3Cell_dist_le hx
    have h2 : ‖f x‖ ≤ ‖f (toEuclid3 (d3FromInt k))‖ + ‖f x - f (toEuclid3 (d3FromInt k))‖ := by
      simpa [add_sub_cancel] using norm_add_le (f (toEuclid3 (d3FromInt k))) (f x - f (toEuclid3 (d3FromInt k)))
    linarith
  have hupper : (K.ncard : ℝ) ≤ (2 * Real.pi / 3) * (R + 5) ^ 3 := by
    have hle : volume (⋃ k ∈ hKfin.toFinset, f '' d3Cell k) ≤
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 5)) :=
      measure_mono hupper_sub
    rw [hU_vol] at hle
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 5)) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hreal
    have hvol := volume_real_closedBall_fin3 (by linarith : 0 ≤ R + 5)
    rw [Measure.real] at hvol
    linarith
  have hlower : (2 * Real.pi / 3) * (max 0 (R - 5)) ^ 3 ≤ (K.ncard : ℝ) := by
    by_cases hR5 : R < 5
    · rw [max_eq_left (by linarith), zero_pow (by norm_num), mul_zero]
      exact Nat.cast_nonneg _
    · push Not at hR5
      rw [max_eq_right (by linarith)]
      have hlower_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R - 5) ⊆
          ⋃ k ∈ hKfin.toFinset, f '' d3Cell k := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        obtain ⟨k, hkcell⟩ := d3Cell_cover (O.symm (y - b))
        have hyf : f (O.symm (y - b)) = y := by simp [f, sub_add_cancel]
        have hk : k ∈ K := by
          change ‖f (toEuclid3 (d3FromInt k))‖ ≤ R
          have hdiff : f (toEuclid3 (d3FromInt k)) - y =
              -O (O.symm (y - b) - toEuclid3 (d3FromInt k)) := by
            simp only [f, map_sub, LinearIsometryEquiv.apply_symm_apply]
            abel
          have h1 : ‖f (toEuclid3 (d3FromInt k)) - y‖ ≤ 5 := by
            rw [hdiff, norm_neg, O.norm_map]
            exact d3Cell_dist_le hkcell
          have h2 : ‖f (toEuclid3 (d3FromInt k))‖ ≤ ‖y‖ + ‖f (toEuclid3 (d3FromInt k)) - y‖ := by
            simpa [add_sub_cancel] using norm_add_le y (f (toEuclid3 (d3FromInt k)) - y)
          linarith
        simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
        exact ⟨k, hk, O.symm (y - b), hkcell, hyf⟩
      have hle : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R - 5)) ≤
          volume (⋃ k ∈ hKfin.toFinset, f '' d3Cell k) :=
        measure_mono hlower_sub
      rw [hU_vol] at hle
      have hfin : (2 : ℝ≥0∞) * (K.ncard : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)
      have hreal := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hreal
      have hvol := volume_real_closedBall_fin3 (by linarith : 0 ≤ R - 5)
      rw [Measure.real] at hvol
      linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  rw [abs_le]
  constructor
  · by_cases hR5 : R < 5
    · have h1 : (2 * Real.pi / 3) * R ^ 3 ≤ (2 * 3.15 / 3) * 125 := by
        have hR2 : R ^ 2 ≤ 25 := by nlinarith
        have hR3 : R ^ 3 ≤ 125 := by nlinarith
        nlinarith
      have hcard0 : (0 : ℝ) ≤ (K.ncard : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hR5
      rw [max_eq_right (by linarith)] at hlower
      have hdiff : R ^ 3 - (R - 5) ^ 3 = 15 * R ^ 2 - 75 * R + 125 := by ring
      nlinarith
  · have hdiff : (R + 5) ^ 3 - R ^ 3 = 15 * R ^ 2 + 75 * R + 125 := by ring
    have h75 : 75 * R ≤ 38 * (1 + R ^ 2) := by nlinarith [sq_nonneg (R - 1)]
    nlinarith

/-! ### 4D slice volume integral and asymptotic density `1 / 2` -/

/-- The 3D volume of the horizontal slice of `B_T` at height `z`. -/
noncomputable def sliceVol (T z : ℝ) : ℝ :=
  (4 * Real.pi / 3) * (max 0 (T ^ 2 - z ^ 2)) ^ ((3 : ℝ) / 2)

lemma sliceVol_nonneg (T z : ℝ) : 0 ≤ sliceVol T z := by
  unfold sliceVol
  positivity

lemma sliceVol_even (T z : ℝ) : sliceVol T (-z) = sliceVol T z := by
  simp [sliceVol]

lemma sliceVol_eq_zero_of_abs_ge {T z : ℝ} (hT : 0 ≤ T) (hz : T ≤ |z|) : sliceVol T z = 0 := by
  have h1 : T ^ 2 - z ^ 2 ≤ 0 := by
    have : T ^ 2 ≤ |z| ^ 2 := by nlinarith [abs_nonneg z]
    rw [sq_abs] at this
    linarith
  simp [sliceVol, max_eq_left h1]

lemma sliceVol_eq_vol3 {T z : ℝ} (h : z ^ 2 ≤ T ^ 2) :
    sliceVol T z = (4 * Real.pi / 3) * (Real.sqrt (T ^ 2 - z ^ 2)) ^ 3 := by
  unfold sliceVol
  have h0 : 0 ≤ T ^ 2 - z ^ 2 := sub_nonneg.mpr h
  rw [max_eq_right h0]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h0]
  norm_num

lemma sliceVol_antitone_nonneg {T z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h : z₁ ≤ z₂) :
    sliceVol T z₂ ≤ sliceVol T z₁ := by
  unfold sliceVol
  have h1 : T ^ 2 - z₂ ^ 2 ≤ T ^ 2 - z₁ ^ 2 := by nlinarith
  have h2 : max 0 (T ^ 2 - z₂ ^ 2) ≤ max 0 (T ^ 2 - z₁ ^ 2) := max_le_max_left 0 h1
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_left _ _) h2 (by norm_num)) (by positivity)

lemma sliceVol_le_max {T z : ℝ} (hT : 0 ≤ T) :
    sliceVol T z ≤ (4 * Real.pi / 3) * T ^ 3 := by
  have h := sliceVol_antitone_nonneg (T := T) (z₁ := 0) (z₂ := |z|) le_rfl (abs_nonneg z)
  have hev : sliceVol T |z| = sliceVol T z := by
    simp [sliceVol, sq_abs]
  rw [hev] at h
  refine h.trans_eq ?_
  rw [sliceVol_eq_vol3 (by nlinarith : (0 : ℝ) ^ 2 ≤ T ^ 2)]
  simp [Real.sqrt_sq hT]

/-- Exact integral of `sliceVol T` over `[-T, T]` equals `vol₄(B_T) = (π²/2) T⁴`. -/
theorem integral_sliceVol {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (-T)..T, sliceVol T u = (Real.pi ^ 2 / 2) * T ^ 4 := by
  by_cases hT0 : T = 0
  · subst hT0; simp
  have hsub : ∫ u in (-T)..T, sliceVol T u =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        sliceVol T (T * Real.sin θ) * (T * Real.cos θ) := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := fun θ => T * Real.sin θ) (f' := fun θ => T * Real.cos θ)
      (g := sliceVol T)
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul T)
      (by fun_prop)
      (by unfold sliceVol; fun_prop)
    simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at h
    exact h.symm
  rw [hsub]
  have hcongr : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      sliceVol T (T * Real.sin θ) * (T * Real.cos θ) =
        (4 * Real.pi / 3) * T ^ 4 * (Real.cos θ) ^ 4 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsq : (T * Real.sin θ) ^ 2 ≤ T ^ 2 := by
      have : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith [sq_nonneg T]
    rw [sliceVol_eq_vol3 hsq]
    have hdiff : T ^ 2 - (T * Real.sin θ) ^ 2 = (T * Real.cos θ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [hdiff, Real.sqrt_sq (mul_nonneg hT hcos)]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let G : ℝ → ℝ := fun θ =>
    (4 * Real.pi / 3) * T ^ 4 *
      ((3 / 8) * θ + (1 / 4) * Real.sin (2 * θ) + (1 / 32) * Real.sin (4 * θ))
  have hG : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt G ((4 * Real.pi / 3) * T ^ 4 * (Real.cos θ) ^ 4) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun x : ℝ => (3 / 8 : ℝ) * x) (3 / 8) θ := by
      simpa using (hasDerivAt_id θ).const_mul (3 / 8 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.sin (2 * x))
        ((1 / 2) * Real.cos (2 * θ)) θ := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h2 := ((Real.hasDerivAt_sin (2 * θ)).comp θ h1).const_mul (1 / 4 : ℝ)
      have hval : (1 / 4 : ℝ) * (Real.cos (2 * θ) * 2) = (1 / 2) * Real.cos (2 * θ) := by ring
      rwa [hval] at h2
    have hd3 : HasDerivAt (fun x : ℝ => (1 / 32 : ℝ) * Real.sin (4 * x))
        ((1 / 8) * Real.cos (4 * θ)) θ := by
      have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 θ := by
        simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
      have h2 := ((Real.hasDerivAt_sin (4 * θ)).comp θ h1).const_mul (1 / 32 : ℝ)
      have hval : (1 / 32 : ℝ) * (Real.cos (4 * θ) * 4) = (1 / 8) * Real.cos (4 * θ) := by ring
      rwa [hval] at h2
    have hsum := ((hd1.add hd2).add hd3).const_mul ((4 * Real.pi / 3) * T ^ 4)
    have htrig : (4 * Real.pi / 3) * T ^ 4 * (3 / 8 + (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ)) =
        (4 * Real.pi / 3) * T ^ 4 * (Real.cos θ) ^ 4 := by
      have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
      rw [h4, h2]; ring
    rwa [htrig] at hsum
  have hint : IntervalIntegrable (fun θ => (4 * Real.pi / 3) * T ^ 4 * (Real.cos θ) ^ 4)
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G]
  have hs1 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hs2 : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hs3 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  have hs4 : Real.sin (4 * -(Real.pi / 2)) = 0 := by
    rw [show 4 * -(Real.pi / 2) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [hs1, hs2, hs3, hs4]
  ring

lemma integral_sliceVol_nonneg {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, sliceVol T u = (Real.pi ^ 2 / 4) * T ^ 4 := by
  have h := integral_sliceVol hT
  have hsplit : ∫ u in (-T)..T, sliceVol T u =
      (∫ u in (-T)..(0 : ℝ), sliceVol T u) + ∫ u in (0 : ℝ)..T, sliceVol T u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hev : ∫ u in (-T)..(0 : ℝ), sliceVol T u = ∫ u in (0 : ℝ)..T, sliceVol T u := by
    have hcomp := intervalIntegral.integral_comp_neg (f := sliceVol T) (a := (0 : ℝ)) (b := T)
    simp only [neg_zero, sliceVol_even] at hcomp
    exact hcomp.symm
  linarith

/-! ### Monotone comparison for integer sums of `sliceVol` -/

lemma sum_range_shift_id (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, f k) + f N = f 0 + ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

lemma sum_antitone_bounds {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ici 0))
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hfint : ContinuousOn f (Set.Ici 0)) (N : ℕ) :
    (∫ x in (0 : ℝ)..(N : ℝ), f x) - f 0 ≤ ∑ k ∈ Finset.range N, f (k : ℝ) ∧
    ∑ k ∈ Finset.range N, f (k : ℝ) ≤ (∫ x in (0 : ℝ)..(N : ℝ), f x) + f 0 := by
  have hstep : ∀ k : ℕ,
      f ((k + 1 : ℕ) : ℝ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ∧
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ≤ f (k : ℝ) := by
    intro k
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hint : IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (hfint.mono (by
        intro x hx
        rw [Set.uIcc_of_le hk] at hx
        exact le_trans (Nat.cast_nonneg k) hx.1)).intervalIntegrable
    constructor
    · have hle : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) ≤ f x :=
        fun x hx => hf (le_trans (Nat.cast_nonneg k) hx.1) (Nat.cast_nonneg _) hx.2
      simpa using intervalIntegral.integral_mono_on hk intervalIntegrable_const hint hle
    · have hle : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), f x ≤ f (k : ℝ) :=
        fun x hx => hf (Nat.cast_nonneg k) (le_trans (Nat.cast_nonneg k) hx.1) hx.1
      simpa using intervalIntegral.integral_mono_on hk hint intervalIntegrable_const hle
  have hsum_int : ∫ x in (0 : ℝ)..(N : ℝ), f x =
      ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : IntervalIntegrable f volume (0 : ℝ) (n : ℝ) :=
        (hfint.mono (by
          intro x hx; rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hx; exact hx.1)).intervalIntegrable
      have h2 : IntervalIntegrable f volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        (hfint.mono (by
          intro x hx
          rw [Set.uIcc_of_le (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))] at hx
          exact le_trans (Nat.cast_nonneg n) hx.1)).intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  rw [hsum_int]
  constructor
  · have h1 : ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ≤
        ∑ k ∈ Finset.range N, f (k : ℝ) :=
      Finset.sum_le_sum fun k _ => (hstep k).2
    linarith [hf0 0 le_rfl]
  · have h1 : ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x :=
      Finset.sum_le_sum fun k _ => (hstep k).1
    have hshift := sum_range_shift_id (fun k : ℕ => f (k : ℝ)) N
    simp only [Nat.cast_zero] at hshift
    linarith [hf0 (N : ℝ) (Nat.cast_nonneg N)]

/-- Slice-volume sum asymptotic:
`(∑_{j : |z_j| ≤ T} sliceVol T (z_j)) / ((π²/2) T⁴) → 1` as `T → ∞`. -/
theorem sum_sliceVol_tendsto (S : FCCStack) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
        ((Real.pi ^ 2 / 2) * T ^ 4))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_nhds.mp S.z_asymptotic_top δ hδpos).exists_forall_of_atTop
  obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_nhds.mp S.z_asymptotic_bot δ hδpos).exists_forall_of_atBot
  let J₀ : ℕ := max 1 (max J₁.natAbs J₂.natAbs)
  have hpos_bd : ∀ k : ℕ, J₀ ≤ k →
      (1 - δ) * (k : ℝ) ≤ S.z (k : ℤ) ∧ S.z (k : ℤ) ≤ (1 + δ) * (k : ℝ) := by
    intro k hk
    have hk1 : J₁ ≤ (k : ℤ) := by
      have : J₁.natAbs ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < J₀) hk)
    have hdist := hJ₁ (k : ℤ) hk1
    rw [Real.dist_eq, abs_lt, Int.cast_natCast] at hdist
    have h1 : 1 - δ ≤ S.z (k : ℤ) / (k : ℝ) := by linarith [hdist.1]
    have h2 : S.z (k : ℤ) / (k : ℝ) ≤ 1 + δ := by linarith [hdist.2]
    exact ⟨(le_div_iff₀ hkpos).mp h1, (div_le_iff₀ hkpos).mp h2⟩
  have hneg_bd : ∀ k : ℕ, J₀ ≤ k →
      (1 - δ) * (k : ℝ) ≤ -S.z (-(k : ℤ)) ∧ -S.z (-(k : ℤ)) ≤ (1 + δ) * (k : ℝ) := by
    intro k hk
    have hk2 : -(k : ℤ) ≤ J₂ := by
      have : J₂.natAbs ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < J₀) hk)
    have hdist := hJ₂ (-(k : ℤ)) hk2
    rw [Real.dist_eq, abs_lt] at hdist
    have hcast : ((-(k : ℤ) : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
    rw [hcast, div_neg] at hdist
    have h1 : 1 - δ < (-S.z (-(k : ℤ))) / (k : ℝ) := by rw [neg_div]; linarith
    have h2 : (-S.z (-(k : ℤ))) / (k : ℝ) < 1 + δ := by rw [neg_div]; linarith
    exact ⟨(le_div_iff₀ hkpos).mp h1.le, (div_le_iff₀ hkpos).mp h2.le⟩
  let Cerr : ℝ := (4 * Real.pi / 3) * (4 * (J₀ : ℝ) + 10)
  let T₀ : ℝ := max 10 (8 * Cerr / (Real.pi ^ 2 * ε) + 4 * (J₀ : ℝ) + 10)
  refine ⟨T₀, fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10) (le_trans (le_max_left _ _) hT)
  have hvolpos : 0 < (Real.pi ^ 2 / 2) * T ^ 4 := by positivity
  let N : ℕ := ⌈T / (1 - δ)⌉₊ + J₀ + 2
  have hact_sub : (S.activeLayers_finite T).toFinset ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro j hj
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
    rw [Finset.mem_Icc]
    by_cases hja : j.natAbs < J₀
    · omega
    · push Not at hja
      have habs : (1 - δ) * (j.natAbs : ℝ) ≤ |S.z j| := by
        rcases Int.natAbs_eq j with hjeq | hjeq
        · have hb := (hpos_bd j.natAbs hja).1
          rw [← hjeq] at hb
          exact le_trans hb (le_abs_self _)
        · have hb := (hneg_bd j.natAbs hja).1
          have hneg : -(j.natAbs : ℤ) = j := by omega
          rw [hneg] at hb
          exact le_trans hb (neg_le_abs _)
      have hle : (j.natAbs : ℝ) ≤ T / (1 - δ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hnat : j.natAbs ≤ ⌈T / (1 - δ)⌉₊ := by
        have : (j.natAbs : ℝ) < (⌈T / (1 - δ)⌉₊ + 1 : ℕ) := by
          push_cast; linarith [Nat.le_ceil (T / (1 - δ))]
        exact Nat.le_of_lt_succ (by exact_mod_cast this)
      omega
  have hsum_eq : ∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sliceVol T (S.z j) := by
    refine Finset.sum_subset hact_sub ?_
    intro j _ hjnot
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hjnot
    exact sliceVol_eq_zero_of_abs_ge hTpos.le hjnot.le
  rw [hsum_eq]
  have hsplit_sum :
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sliceVol T (S.z j) =
        (∑ j ∈ Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ), sliceVol T (S.z j)) +
        (∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (k : ℤ))) +
        (∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (-(k : ℤ)))) := by
    have hJN : J₀ ≤ N := by omega
    have h1 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        (Finset.Icc (-(N : ℤ)) (-(J₀ : ℤ)) ∪ Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ)) ∪
          Finset.Icc (J₀ : ℤ) (N : ℤ) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo]; omega
    rw [h1, Finset.sum_union, Finset.sum_union]
    · have hpos_img : ∑ j ∈ Finset.Icc (J₀ : ℤ) (N : ℤ), sliceVol T (S.z j) =
          ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (k : ℤ)) := by
        refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro _ _ _ _ h; exact Int.ofNat.inj h
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j.toNat, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro _ _; rfl
      have hneg_img : ∑ j ∈ Finset.Icc (-(N : ℤ)) (-(J₀ : ℤ)), sliceVol T (S.z j) =
          ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (-(k : ℤ))) := by
        refine (Finset.sum_bij (fun (k : ℕ) _ => -(k : ℤ)) ?_ ?_ ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro _ _ _ _ h; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨(-j).toNat, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro _ _; rfl
      rw [hpos_img, hneg_img]
      ring
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioo] at hj1 hj2; omega
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hj1 hj2; omega
  have hscaled_sum : ∀ c : ℝ, 1 - δ ≤ c → c ≤ 1 + δ →
      |((∑ k ∈ Finset.range (N + 1), sliceVol T (c * (k : ℝ))) -
          (1 / c) * ((Real.pi ^ 2 / 4) * T ^ 4))| ≤ (4 * Real.pi / 3) * T ^ 3 := by
    intro c hc1 hc2
    have hcpos : 0 < c := by linarith
    have hanti : AntitoneOn (fun x => sliceVol T (c * x)) (Set.Ici 0) := fun x hx y hy hxy =>
      sliceVol_antitone_nonneg (mul_nonneg hcpos.le hx) (mul_le_mul_of_nonneg_left hxy hcpos.le)
    have hcont : ContinuousOn (fun x => sliceVol T (c * x)) (Set.Ici 0) := by
      unfold sliceVol; exact (by fun_prop : Continuous _).continuousOn
    have hbd := sum_antitone_bounds hanti (fun x _ => sliceVol_nonneg T (c * x)) hcont (N + 1)
    have hN_ge : T ≤ c * ((N + 1 : ℕ) : ℝ) := by
      have h1 : T / (1 - δ) ≤ (N : ℝ) := by
        have hceil := Nat.le_ceil (T / (1 - δ))
        have hNle : (⌈T / (1 - δ)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ⌈T / (1 - δ)⌉₊ ≤ N)
        linarith
      have h2 : T ≤ (N : ℝ) * (1 - δ) := (div_le_iff₀ (by linarith)).mp h1
      have h3 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hint_eq : ∫ x in (0 : ℝ)..((N + 1 : ℕ) : ℝ), sliceVol T (c * x) =
        (1 / c) * ((Real.pi ^ 2 / 4) * T ^ 4) := by
      have hcomp := intervalIntegral.integral_comp_mul_left (f := sliceVol T)
        (a := 0) (b := ((N + 1 : ℕ) : ℝ)) (c := c) hcpos.ne'
      simp only [mul_zero, smul_eq_mul] at hcomp
      rw [hcomp]
      have hsplit_int : ∫ u in (0 : ℝ)..(c * ((N + 1 : ℕ) : ℝ)), sliceVol T u =
          (∫ u in (0 : ℝ)..T, sliceVol T u) +
            ∫ u in T..(c * ((N + 1 : ℕ) : ℝ)), sliceVol T u :=
        (intervalIntegral.integral_add_adjacent_intervals
          (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)
          (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)).symm
      have htail : ∫ u in T..(c * ((N + 1 : ℕ) : ℝ)), sliceVol T u = 0 := by
        have hcongr : ∫ u in T..(c * ((N + 1 : ℕ) : ℝ)), sliceVol T u =
            ∫ _u in T..(c * ((N + 1 : ℕ) : ℝ)), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hN_ge] at hu
          exact sliceVol_eq_zero_of_abs_ge hTpos.le (by rw [abs_of_nonneg (le_trans hTpos.le hu.1)]; exact hu.1)
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hsplit_int, htail, add_zero, integral_sliceVol_nonneg hTpos.le]
      ring
    have hf0 : sliceVol T (c * 0) = (4 * Real.pi / 3) * T ^ 3 := by
      rw [mul_zero, sliceVol_eq_vol3 (by nlinarith : (0 : ℝ) ^ 2 ≤ T ^ 2)]
      simp [Real.sqrt_sq hTpos.le]
    rw [hint_eq, hf0] at hbd
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hmax : (4 * Real.pi / 3) * T ^ 3 ≥ 0 := by positivity
  have hmid_le : ∑ j ∈ Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ), sliceVol T (S.z j) ≤
      (2 * (J₀ : ℝ)) * ((4 * Real.pi / 3) * T ^ 3) := by
    calc ∑ j ∈ Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ), sliceVol T (S.z j)
        ≤ ∑ _j ∈ Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ), ((4 * Real.pi / 3) * T ^ 3) :=
          Finset.sum_le_sum fun _ _ => sliceVol_le_max hTpos.le
      _ = ((Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ)).card : ℝ) * ((4 * Real.pi / 3) * T ^ 3) := by simp
      _ ≤ (2 * (J₀ : ℝ)) * ((4 * Real.pi / 3) * T ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ hmax
          have hcard : (Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ)).card ≤ 2 * J₀ := by
            rw [Int.card_Ioo]
            have : ((J₀ : ℤ) - -(J₀ : ℤ) - 1) ≤ (2 * J₀ : ℤ) := by omega
            omega
          exact_mod_cast hcard
  have hmid_nonneg : 0 ≤ ∑ j ∈ Finset.Ioo (-(J₀ : ℤ)) (J₀ : ℤ), sliceVol T (S.z j) :=
    Finset.sum_nonneg fun _ _ => sliceVol_nonneg _ _
  have hinit_le : ∀ c : ℝ, ∑ k ∈ Finset.range J₀, sliceVol T (c * (k : ℝ)) ≤
      (J₀ : ℝ) * ((4 * Real.pi / 3) * T ^ 3) := by
    intro c
    calc ∑ k ∈ Finset.range J₀, sliceVol T (c * (k : ℝ))
        ≤ ∑ _k ∈ Finset.range J₀, ((4 * Real.pi / 3) * T ^ 3) :=
          Finset.sum_le_sum fun _ _ => sliceVol_le_max hTpos.le
      _ = (J₀ : ℝ) * ((4 * Real.pi / 3) * T ^ 3) := by simp
  have hIcc_eq_sub : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.Icc J₀ N, f k =
        (∑ k ∈ Finset.range (N + 1), f k) - ∑ k ∈ Finset.range J₀, f k := by
    intro f
    have hdisj : Disjoint (Finset.range J₀) (Finset.Icc J₀ N) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.range J₀ ∪ Finset.Icc J₀ N = Finset.range (N + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]; ring
  have hpos_upper : ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (k : ℤ)) ≤
      ∑ k ∈ Finset.range (N + 1), sliceVol T ((1 - δ) * (k : ℝ)) := by
    calc ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (k : ℤ))
        ≤ ∑ k ∈ Finset.Icc J₀ N, sliceVol T ((1 - δ) * (k : ℝ)) :=
          Finset.sum_le_sum fun k hk => by
            have hk' : J₀ ≤ k := (Finset.mem_Icc.mp hk).1
            exact sliceVol_antitone_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg k))
              (hpos_bd k hk').1
      _ ≤ ∑ k ∈ Finset.range (N + 1), sliceVol T ((1 - δ) * (k : ℝ)) := by
          rw [hIcc_eq_sub]
          linarith [Finset.sum_nonneg (s := Finset.range J₀) fun k _ => sliceVol_nonneg T ((1 - δ) * (k : ℝ))]
  have hneg_upper : ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (-(k : ℤ))) ≤
      ∑ k ∈ Finset.range (N + 1), sliceVol T ((1 - δ) * (k : ℝ)) := by
    calc ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (-(k : ℤ)))
        ≤ ∑ k ∈ Finset.Icc J₀ N, sliceVol T ((1 - δ) * (k : ℝ)) :=
          Finset.sum_le_sum fun k hk => by
            have hk' : J₀ ≤ k := (Finset.mem_Icc.mp hk).1
            rw [← sliceVol_even T (S.z (-(k : ℤ)))]
            exact sliceVol_antitone_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg k))
              (hneg_bd k hk').1
      _ ≤ ∑ k ∈ Finset.range (N + 1), sliceVol T ((1 - δ) * (k : ℝ)) := by
          rw [hIcc_eq_sub]
          linarith [Finset.sum_nonneg (s := Finset.range J₀) fun k _ => sliceVol_nonneg T ((1 - δ) * (k : ℝ))]
  have hpos_lower : (∑ k ∈ Finset.range (N + 1), sliceVol T ((1 + δ) * (k : ℝ))) -
      (J₀ : ℝ) * ((4 * Real.pi / 3) * T ^ 3) ≤
      ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (k : ℤ)) := by
    have h1 : ∑ k ∈ Finset.Icc J₀ N, sliceVol T ((1 + δ) * (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (k : ℤ)) :=
      Finset.sum_le_sum fun k hk => by
        have hk' : J₀ ≤ k := (Finset.mem_Icc.mp hk).1
        have hnn : 0 ≤ S.z (k : ℤ) := le_trans (mul_nonneg (by linarith) (Nat.cast_nonneg k)) (hpos_bd k hk').1
        exact sliceVol_antitone_nonneg hnn (hpos_bd k hk').2
    rw [hIcc_eq_sub] at h1
    linarith [hinit_le (1 + δ)]
  have hneg_lower : (∑ k ∈ Finset.range (N + 1), sliceVol T ((1 + δ) * (k : ℝ))) -
      (J₀ : ℝ) * ((4 * Real.pi / 3) * T ^ 3) ≤
      ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (-(k : ℤ))) := by
    have h1 : ∑ k ∈ Finset.Icc J₀ N, sliceVol T ((1 + δ) * (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc J₀ N, sliceVol T (S.z (-(k : ℤ))) :=
      Finset.sum_le_sum fun k hk => by
        have hk' : J₀ ≤ k := (Finset.mem_Icc.mp hk).1
        rw [← sliceVol_even T (S.z (-(k : ℤ)))]
        have hnn : 0 ≤ -S.z (-(k : ℤ)) := le_trans (mul_nonneg (by linarith) (Nat.cast_nonneg k)) (hneg_bd k hk').1
        exact sliceVol_antitone_nonneg hnn (hneg_bd k hk').2
    rw [hIcc_eq_sub] at h1
    linarith [hinit_le (1 + δ)]
  have hsc_lo := abs_le.mp (hscaled_sum (1 + δ) (by linarith) le_rfl)
  have hsc_hi := abs_le.mp (hscaled_sum (1 - δ) le_rfl (by linarith))
  have hCerr_small : Cerr * T ^ 3 < (ε / 4) * ((Real.pi ^ 2 / 2) * T ^ 4) := by
    have hTge : 8 * Cerr / (Real.pi ^ 2 * ε) < T := by
      have h1 : 8 * Cerr / (Real.pi ^ 2 * ε) + 4 * (J₀ : ℝ) + 10 ≤ T :=
        le_trans (le_max_right _ _) hT
      have hJ0nn : (0 : ℝ) ≤ 4 * (J₀ : ℝ) := by positivity
      linarith
    have hden : 0 < Real.pi ^ 2 * ε := by positivity
    have hmul : 8 * Cerr < T * (Real.pi ^ 2 * ε) := (div_lt_iff₀ hden).mp hTge
    have hT3 : 0 < T ^ 3 := by positivity
    nlinarith
  have htotal_upper : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sliceVol T (S.z j) ≤
      (1 / (1 - δ)) * ((Real.pi ^ 2 / 2) * T ^ 4) + Cerr * T ^ 3 := by
    rw [hsplit_sum]
    have hcoef : Cerr * T ^ 3 = (4 * (J₀ : ℝ) + 10) * ((4 * Real.pi / 3) * T ^ 3) := by
      simp only [Cerr]; ring
    linarith
  have htotal_lower : (1 / (1 + δ)) * ((Real.pi ^ 2 / 2) * T ^ 4) - Cerr * T ^ 3 ≤
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sliceVol T (S.z j) := by
    rw [hsplit_sum]
    have hcoef : Cerr * T ^ 3 = (4 * (J₀ : ℝ) + 10) * ((4 * Real.pi / 3) * T ^ 3) := by
      simp only [Cerr]; ring
    linarith
  have hinv_hi : 1 / (1 - δ) - 1 ≤ ε / 2 := by
    rw [div_sub_one (by linarith : (1 - δ) ≠ 0)]
    have hnum : 1 - (1 - δ) = δ := by ring
    rw [hnum, div_le_iff₀ (by linarith : 0 < 1 - δ)]
    nlinarith
  have hinv_lo : 1 - 1 / (1 + δ) ≤ ε / 2 := by
    rw [one_sub_div (by linarith : (1 + δ) ≠ 0)]
    have hnum : 1 + δ - 1 = δ := by ring
    rw [hnum, div_le_iff₀ (by linarith : 0 < 1 + δ)]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hvolpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hvolpos]
    nlinarith

/-- **Proof of Main Theorem Part 1 (Density `1 / 2`):**
`S.ballPoints T` is finite for every `T` and `|S.ballPoints T| / vol₄(B_T) → 1 / 2` as `T → ∞`. -/
theorem main_theorem_density_proof (S : FCCStack) :
    (∀ T : ℝ, (S.ballPoints T).Finite) ∧
    Tendsto (fun T : ℝ =>
      ((S.ballPoints T).ncard : ℝ) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T))
      atTop (nhds (1 / 2 : ℝ)) := by
  refine ⟨S.ballPoints_finite, ?_⟩
  have hcount_err : ∀ᶠ T : ℝ in atTop,
      |((S.ballPoints T).ncard : ℝ) -
        (1 / 2) * ∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)| ≤
      500 * (((S.activeLayers_finite T).toFinset.card : ℝ) * (1 + T ^ 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 ≤ T := by linarith
    let A := (S.activeLayers_finite T).toFinset
    have hdecomp : S.ballPoints T = ⋃ j ∈ A, (S.layerSet j ∩ Metric.closedBall 0 T) := by
      ext p
      simp only [FCCStack.ballPoints, FCCStack.points, Set.mem_inter_iff, Set.mem_iUnion,
        A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨j, hj⟩, hball⟩
        refine ⟨j, ?_, hj, hball⟩
        rcases hj with ⟨v, _, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        have hnorm := embedLayer_norm_sq (S.O j (toEuclid3 v) + S.b j) (S.z j)
        have hsq : (S.z j) ^ 2 ≤ T ^ 2 := by
          have hb2 : ‖embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j)‖ ^ 2 ≤ T ^ 2 := by
            nlinarith [norm_nonneg (embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j))]
          nlinarith [sq_nonneg ‖S.O j (toEuclid3 v) + S.b j‖]
        rw [abs_le]; constructor <;> nlinarith
      · rintro ⟨j, _, hj, hball⟩
        exact ⟨⟨j, hj⟩, hball⟩
    have hcard_sum : (S.ballPoints T).ncard =
        ∑ j ∈ A, (S.layerSet j ∩ Metric.closedBall 0 T).ncard := by
      rw [hdecomp]
      have hfin : ∀ j ∈ A, (S.layerSet j ∩ Metric.closedBall 0 T).Finite :=
        fun j _ => S.layerBall_finite j T
      have hUfin : (⋃ j ∈ A, (S.layerSet j ∩ Metric.closedBall 0 T)).Finite :=
        A.finite_toSet.biUnion hfin
      rw [Set.ncard_eq_toFinset_card _ hUfin]
      have htf : hUfin.toFinset = A.biUnion (fun j => (S.layerBall_finite j T).toFinset) := by
        ext p
        simp [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion]
        tauto
      rw [htf, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Set.ncard_eq_toFinset_card _ (S.layerBall_finite j T)]
      · intro j₁ _ j₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Set.Finite.mem_toFinset] at hp1 hp2
        exact Set.disjoint_left.mp (S.layerSet_disjoint hne) hp1.1 hp2.1
    have hlayer_err : ∀ j ∈ A,
        |((S.layerSet j ∩ Metric.closedBall 0 T).ncard : ℝ) - (1 / 2) * sliceVol T (S.z j)| ≤
          500 * (1 + T ^ 2) := by
      intro j hj
      have hjabs : |S.z j| ≤ T := by simpa [A] using hj
      have hsq : (S.z j) ^ 2 ≤ T ^ 2 := by
        have := sq_abs (S.z j)
        nlinarith [abs_nonneg (S.z j)]
      let R : ℝ := Real.sqrt (T ^ 2 - (S.z j) ^ 2)
      have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      have hRsq : R ^ 2 = T ^ 2 - (S.z j) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
      have hRle : R ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg (S.z j)]
      let Dj : Set (Fin 3 → ℤ) := { v | v ∈ D3 ∧ ‖S.O j (toEuclid3 v) + S.b j‖ ≤ R }
      let g : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 4) :=
        fun v => embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j)
      have hginj : Function.Injective g := by
        intro v₁ v₂ h
        have hx := (embedLayer_inj h).1
        exact toEuclid3_injective ((S.O j).injective (add_right_cancel hx))
      have himg : g '' Dj = S.layerSet j ∩ Metric.closedBall 0 T := by
        ext p
        constructor
        · rintro ⟨v, ⟨hv, hnorm⟩, rfl⟩
          refine ⟨⟨v, hv, rfl⟩, ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hn2 : ‖g v‖ ^ 2 ≤ T ^ 2 := by
            simp only [g, embedLayer_norm_sq]
            have : ‖S.O j (toEuclid3 v) + S.b j‖ ^ 2 ≤ R ^ 2 := by
              nlinarith [norm_nonneg (S.O j (toEuclid3 v) + S.b j)]
            linarith
          nlinarith [norm_nonneg (g v)]
        · rintro ⟨⟨v, hv, rfl⟩, hball⟩
          refine ⟨v, ⟨hv, ?_⟩, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          have hn2 : ‖S.O j (toEuclid3 v) + S.b j‖ ^ 2 ≤ R ^ 2 := by
            have := embedLayer_norm_sq (S.O j (toEuclid3 v) + S.b j) (S.z j)
            have hb2 : ‖embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j)‖ ^ 2 ≤ T ^ 2 := by
              nlinarith [norm_nonneg (embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j))]
            linarith
          nlinarith [norm_nonneg (S.O j (toEuclid3 v) + S.b j)]
      rw [← himg, Set.ncard_image_of_injective Dj hginj]
      have hbd := (d3_ball_count_bounds (S.O j) (S.b j) hR0).2
      have hsv : (1 / 2 : ℝ) * sliceVol T (S.z j) = (2 * Real.pi / 3) * R ^ 3 := by
        rw [sliceVol_eq_vol3 hsq]
        ring
      rw [hsv]
      exact hbd.trans (by nlinarith)
    rw [hcard_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ A, (((S.layerSet j ∩ Metric.closedBall 0 T).ncard : ℝ) - (1 / 2) * sliceVol T (S.z j))|
        ≤ ∑ j ∈ A, |((S.layerSet j ∩ Metric.closedBall 0 T).ncard : ℝ) - (1 / 2) * sliceVol T (S.z j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ A, (500 * (1 + T ^ 2)) := Finset.sum_le_sum hlayer_err
      _ = 500 * ((A.card : ℝ) * (1 + T ^ 2)) := by simp; ring
  have hact_card : ∀ᶠ T : ℝ in atTop,
      ((S.activeLayers_finite T).toFinset.card : ℝ) ≤ 5 * T := by
    obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_nhds.mp S.z_asymptotic_top (1 / 2) (by norm_num)).exists_forall_of_atTop
    obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_nhds.mp S.z_asymptotic_bot (1 / 2) (by norm_num)).exists_forall_of_atBot
    let J₀ : ℕ := max 1 (max J₁.natAbs J₂.natAbs)
    filter_upwards [eventually_ge_atTop (4 * (J₀ : ℝ) + 10)] with T hT
    let M : ℕ := ⌈2 * T⌉₊ + J₀
    have hsub : (S.activeLayers_finite T).toFinset ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro j hj
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_Icc]
      by_cases hja : j.natAbs < J₀
      · omega
      · push Not at hja
        have hjpos : (0 : ℝ) < (j.natAbs : ℝ) := by
          have : 0 < j.natAbs := lt_of_lt_of_le (by omega : 0 < J₀) hja
          exact_mod_cast this
        have habs : (1 / 2 : ℝ) * (j.natAbs : ℝ) ≤ |S.z j| := by
          rcases Int.natAbs_eq j with hjeq | hjeq
          · have hk1 : J₁ ≤ j := by omega
            have hd := hJ₁ j hk1
            rw [Real.dist_eq, abs_lt] at hd
            have hjcast : (j : ℝ) = (j.natAbs : ℝ) := by
              conv_lhs => rw [hjeq]
              simp
            rw [hjcast] at hd
            have h1 : (1 / 2 : ℝ) * (j.natAbs : ℝ) ≤ S.z j :=
              (le_div_iff₀ hjpos).mp (by linarith)
            exact h1.trans (le_abs_self _)
          · have hk2 : j ≤ J₂ := by omega
            have hd := hJ₂ j hk2
            rw [Real.dist_eq, abs_lt] at hd
            have hjcast : (j : ℝ) = -(j.natAbs : ℝ) := by
              conv_lhs => rw [hjeq]
              simp
            rw [hjcast, div_neg] at hd
            have h1 : (1 / 2 : ℝ) * (j.natAbs : ℝ) ≤ -S.z j := by
              have hdiv : 1 / 2 ≤ (-S.z j) / (j.natAbs : ℝ) := by rw [neg_div]; linarith
              exact (le_div_iff₀ hjpos).mp hdiv
            exact h1.trans (neg_le_abs _)
        have hle : (j.natAbs : ℝ) ≤ 2 * T := by linarith
        have hnat : j.natAbs ≤ ⌈2 * T⌉₊ := by
          have : (j.natAbs : ℝ) < (⌈2 * T⌉₊ + 1 : ℕ) := by
            push_cast; linarith [Nat.le_ceil (2 * T)]
          exact Nat.le_of_lt_succ (by exact_mod_cast this)
        omega
    have hcard_le : (S.activeLayers_finite T).toFinset.card ≤ 2 * M + 1 := by
      have := Finset.card_le_card hsub
      rw [Int.card_Icc] at this
      omega
    have hceil_lt : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
    have hMcast : (M : ℝ) = (⌈2 * T⌉₊ : ℝ) + (J₀ : ℝ) := by push_cast [M]; rfl
    have hcard_real : ((S.activeLayers_finite T).toFinset.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith
  have hmain : Tendsto (fun T : ℝ =>
      (1 / 2) * ((∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
        ((Real.pi ^ 2 / 2) * T ^ 4)))
      atTop (nhds (1 / 2 : ℝ)) := by
    simpa using (sum_sliceVol_tendsto S).const_mul (1 / 2 : ℝ)
  rw [Metric.tendsto_atTop] at hmain ⊢
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hmain (ε / 2) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hcount_err.exists_forall_of_atTop
  obtain ⟨T₃, hT₃⟩ := hact_card.exists_forall_of_atTop
  refine ⟨max (max T₁ (max T₂ T₃)) (max 2 (20000 / (Real.pi ^ 2 * ε) + 1)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT
  have hT_ge2 : 2 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_big : 20000 / (Real.pi ^ 2 * ε) + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hTpos : 0 < T := by linarith
  rw [volume_real_closedBall_fin4 hTpos.le]
  have hvolpos : 0 < (Real.pi ^ 2 / 2) * T ^ 4 := by positivity
  have herr1 := hT₁ T hT1
  have herr2 := hT₂ T hT2
  have herr3 := hT₃ T hT3
  have hdiff : |((S.ballPoints T).ncard : ℝ) / ((Real.pi ^ 2 / 2) * T ^ 4) -
      (1 / 2) * ((∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
        ((Real.pi ^ 2 / 2) * T ^ 4))| < ε / 2 := by
    have hrew : ((S.ballPoints T).ncard : ℝ) / ((Real.pi ^ 2 / 2) * T ^ 4) -
        (1 / 2) * ((∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
          ((Real.pi ^ 2 / 2) * T ^ 4)) =
        (((S.ballPoints T).ncard : ℝ) -
          (1 / 2) * ∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
          ((Real.pi ^ 2 / 2) * T ^ 4) := by ring
    rw [hrew, abs_div, abs_of_pos hvolpos, div_lt_iff₀ hvolpos]
    have h1T2 : 1 + T ^ 2 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : 500 * (((S.activeLayers_finite T).toFinset.card : ℝ) * (1 + T ^ 2)) ≤
        5000 * T ^ 3 := by
      have hcard0 : 0 ≤ ((S.activeLayers_finite T).toFinset.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hden : 0 < Real.pi ^ 2 * ε := by positivity
    have hTgt : 20000 / (Real.pi ^ 2 * ε) < T := by linarith
    have hmul : 20000 < T * (Real.pi ^ 2 * ε) := (div_lt_iff₀ hden).mp hTgt
    have hT3pos : 0 < T ^ 3 := by positivity
    nlinarith
  rw [Real.dist_eq] at herr1 ⊢
  calc |((S.ballPoints T).ncard : ℝ) / ((Real.pi ^ 2 / 2) * T ^ 4) - 1 / 2|
      = |(((S.ballPoints T).ncard : ℝ) / ((Real.pi ^ 2 / 2) * T ^ 4) -
          (1 / 2) * ((∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
            ((Real.pi ^ 2 / 2) * T ^ 4))) +
         ((1 / 2) * ((∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)) /
            ((Real.pi ^ 2 / 2) * T ^ 4)) - 1 / 2)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff herr1
    _ = ε := by ring

/-! ### Unimodal slice-volume shift bound & weighted gap asymptotics (for §§5–6) -/

lemma sum_abs_sliceVol_step_le (S : FCCStack) {T : ℝ} (hT : 0 ≤ T) (a b : ℤ) :
    ∑ j ∈ Finset.Icc a b, |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| ≤
      2 * ((4 * Real.pi / 3) * T ^ 3) := by
  by_cases hab : b < a
  · simp [Finset.Icc_eq_empty (not_le.mpr hab)]
    positivity
  push Not at hab
  have hstep_sign : ∀ j : ℤ,
      (S.z (j + 1) ≤ 0 → sliceVol T (S.z j) ≤ sliceVol T (S.z (j + 1))) ∧
      (0 ≤ S.z j → sliceVol T (S.z (j + 1)) ≤ sliceVol T (S.z j)) := by
    intro j
    have hlt : S.z j ≤ S.z (j + 1) := (S.z_strictMono (by omega : j < j + 1)).le
    constructor
    · intro hle
      rw [← sliceVol_even T (S.z j), ← sliceVol_even T (S.z (j + 1))]
      exact sliceVol_antitone_nonneg (by linarith) (by linarith)
    · intro hge
      exact sliceVol_antitone_nonneg hge hlt
  suffices hgen : ∀ (n : ℕ) (a : ℤ),
      (S.z a ≤ 0 →
        ∑ k ∈ Finset.range n, |sliceVol T (S.z (a + k + 1)) - sliceVol T (S.z (a + k))| ≤
          2 * ((4 * Real.pi / 3) * T ^ 3) - sliceVol T (S.z a) - sliceVol T (S.z (a + n))) ∧
      (0 ≤ S.z a →
        ∑ k ∈ Finset.range n, |sliceVol T (S.z (a + k + 1)) - sliceVol T (S.z (a + k))| ≤
          sliceVol T (S.z a) - sliceVol T (S.z (a + n))) by
    have hsum_eq : ∑ j ∈ Finset.Icc a b, |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| =
        ∑ k ∈ Finset.range ((b - a + 1).toNat),
          |sliceVol T (S.z (a + k + 1)) - sliceVol T (S.z (a + k))| := by
      refine (Finset.sum_bij (fun (k : ℕ) _ => a + (k : ℤ)) ?_ ?_ ?_ ?_).symm
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨(j - a).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro k _; ring_nf
    rw [hsum_eq]
    rcases le_total (S.z a) 0 with hle | hge
    · have h1 := (hgen (b - a + 1).toNat a).1 hle
      linarith [sliceVol_nonneg T (S.z a), sliceVol_nonneg T (S.z (a + ((b - a + 1).toNat : ℤ)))]
    · have h1 := (hgen (b - a + 1).toNat a).2 hge
      have hM0 : (0 : ℝ) ≤ (4 * Real.pi / 3) * T ^ 3 := by positivity
      linarith [sliceVol_le_max (z := S.z a) hT, sliceVol_nonneg T (S.z (a + ((b - a + 1).toNat : ℤ)))]
  intro n
  induction n with
  | zero =>
    intro a
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
      linarith [sliceVol_le_max (z := S.z a) hT]
    · simp
  | succ n ih =>
    intro a
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        |sliceVol T (S.z (a + k + 1)) - sliceVol T (S.z (a + k))| =
        |sliceVol T (S.z (a + 1)) - sliceVol T (S.z a)| +
        ∑ k ∈ Finset.range n,
          |sliceVol T (S.z ((a + 1) + k + 1)) - sliceVol T (S.z ((a + 1) + k))| := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring_nf
    have hcast : a + ((n + 1 : ℕ) : ℤ) = (a + 1) + (n : ℤ) := by push_cast; ring
    rw [hsplit, hcast]
    constructor
    · intro ha
      rcases le_total (S.z (a + 1)) 0 with ha1 | ha1
      · have hinc := (hstep_sign a).1 ha1
        rw [abs_of_nonneg (sub_nonneg.mpr hinc)]
        linarith [(ih (a + 1)).1 ha1]
      · have h2 := (ih (a + 1)).2 ha1
        have hM1 := sliceVol_le_max (z := S.z a) hT
        have hM2 := sliceVol_le_max (z := S.z (a + 1)) hT
        have hnn1 := sliceVol_nonneg T (S.z a)
        have hnn2 := sliceVol_nonneg T (S.z (a + 1))
        rcases le_total (sliceVol T (S.z a)) (sliceVol T (S.z (a + 1))) with hle | hge
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith
    · intro ha
      have ha1 : 0 ≤ S.z (a + 1) := le_trans ha (S.z_strictMono (by omega : a < a + 1)).le
      have hdec := (hstep_sign a).2 ha
      rw [abs_of_nonpos (sub_nonpos.mpr hdec)]
      linarith [(ih (a + 1)).2 ha1]

lemma sum_abs_sliceVol_shift_le (S : FCCStack) {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (a b : ℤ) :
    ∑ j ∈ Finset.Icc a b, |sliceVol T (S.z (j + m)) - sliceVol T (S.z j)| ≤
      2 * (m : ℝ) * ((4 * Real.pi / 3) * T ^ 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htri : ∀ j : ℤ,
        |sliceVol T (S.z (j + (m + 1 : ℕ))) - sliceVol T (S.z j)| ≤
        |sliceVol T (S.z ((j + m) + 1)) - sliceVol T (S.z (j + m))| +
        |sliceVol T (S.z (j + m)) - sliceVol T (S.z j)| := by
      intro j
      have h1 : j + ((m + 1 : ℕ) : ℤ) = (j + m) + 1 := by push_cast; ring
      rw [h1]
      simpa [sub_add_sub_cancel] using
        abs_add_le (sliceVol T (S.z ((j + m) + 1)) - sliceVol T (S.z (j + m)))
          (sliceVol T (S.z (j + m)) - sliceVol T (S.z j))
    have hstep : ∑ j ∈ Finset.Icc a b,
        |sliceVol T (S.z ((j + m) + 1)) - sliceVol T (S.z (j + m))| =
        ∑ k ∈ Finset.Icc (a + m) (b + m), |sliceVol T (S.z (k + 1)) - sliceVol T (S.z k)| := by
      refine Finset.sum_bij (fun j _ => j + (m : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - m, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro _ _; rfl
    calc ∑ j ∈ Finset.Icc a b, |sliceVol T (S.z (j + (m + 1 : ℕ))) - sliceVol T (S.z j)|
        ≤ ∑ j ∈ Finset.Icc a b,
            (|sliceVol T (S.z ((j + m) + 1)) - sliceVol T (S.z (j + m))| +
             |sliceVol T (S.z (j + m)) - sliceVol T (S.z j)|) := Finset.sum_le_sum fun j _ => htri j
      _ = (∑ j ∈ Finset.Icc a b, |sliceVol T (S.z ((j + m) + 1)) - sliceVol T (S.z (j + m))|) +
          (∑ j ∈ Finset.Icc a b, |sliceVol T (S.z (j + m)) - sliceVol T (S.z j)|) := Finset.sum_add_distrib
      _ ≤ 2 * ((4 * Real.pi / 3) * T ^ 3) + 2 * (m : ℝ) * ((4 * Real.pi / 3) * T ^ 3) := by
          rw [hstep]
          exact add_le_add (sum_abs_sliceVol_step_le S hT (a + m) (b + m)) ih
      _ = 2 * ((m + 1 : ℕ) : ℝ) * ((4 * Real.pi / 3) * T ^ 3) := by push_cast; ring

/-- Shifted consecutive gap bound: for any fixed `m : ℕ` and `η > 0`, eventually for all `j` with
`|z_j| ≤ T` or `|z_{j+m}| ≤ T` or `|z_{j+m+1}| ≤ T`, we have `z_{j+m+1} - z_{j+m} ≤ η T`. -/
theorem shift_gap_div_T_small (S : FCCStack) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ j : ℤ,
      (|S.z j| ≤ T ∨ |S.z (j + m)| ≤ T ∨ |S.z (j + m + 1)| ≤ T) →
      S.z (j + m + 1) - S.z (j + m) ≤ η * T := by
  let δ : ℝ := min (1 / 4) (η / 24)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : δ ≤ η / 24 := min_le_right _ _
  obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_nhds.mp S.z_asymptotic_top δ hδpos).exists_forall_of_atTop
  obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_nhds.mp S.z_asymptotic_bot δ hδpos).exists_forall_of_atBot
  let J₀ : ℕ := max (m + 2) (max J₁.natAbs J₂.natAbs)
  let F := Finset.Icc (-(J₀ : ℤ) - (m : ℤ) - 2) ((J₀ : ℤ) + (m : ℤ) + 2)
  let Cgap : ℝ := F.sup' ⟨0, by simp [F]; omega⟩ (fun j => S.z (j + m + 1) - S.z (j + m))
  have hC0 : 0 ≤ Cgap := by
    have h0F : (0 : ℤ) ∈ F := by simp [F]; omega
    have := Finset.le_sup' (f := fun k => S.z (k + m + 1) - S.z (k + m)) h0F
    linarith [S.z_strictMono (by omega : (0 : ℤ) + m < 0 + m + 1)]
  filter_upwards [eventually_ge_atTop (max 10 ((Cgap + 4 * (m : ℝ) + 10) / η + 1))] with T hT
  have hTpos : 0 < T := by linarith [le_trans (le_max_left _ _) hT]
  have hT_big : Cgap + 4 * (m : ℝ) + 10 ≤ η * T := by
    have h2 : (Cgap + 4 * (m : ℝ) + 10) / η ≤ T := by linarith [le_trans (le_max_right _ _) hT]
    linarith [(div_le_iff₀ hη).mp h2]
  intro j hj
  by_cases hsmall : j.natAbs ≤ J₀ + m + 2
  · have hjF : j ∈ F := by simp only [F, Finset.mem_Icc]; omega
    have h1 : S.z (j + m + 1) - S.z (j + m) ≤ Cgap :=
      Finset.le_sup' (f := fun k => S.z (k + m + 1) - S.z (k + m)) hjF
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  · push Not at hsmall
    rcases le_total 0 j with hj0 | hj0
    · have hj_ge : J₁ ≤ j := by omega
      have hjm_ge : J₁ ≤ j + m := by omega
      have hjm1_ge : J₁ ≤ j + m + 1 := by omega
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hjmpos : (0 : ℝ) < ((j + m : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < j + m)
      have hjm1pos : (0 : ℝ) < ((j + m + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < j + m + 1)
      have hd0 := abs_lt.mp (by simpa [Real.dist_eq] using hJ₁ j hj_ge)
      have hdm := abs_lt.mp (by simpa [Real.dist_eq] using hJ₁ (j + m) hjm_ge)
      have hdm1 := abs_lt.mp (by simpa [Real.dist_eq] using hJ₁ (j + m + 1) hjm1_ge)
      have hlo0 : (1 - δ) * (j : ℝ) ≤ S.z j := (le_div_iff₀ hjpos).mp (by linarith [hd0.1])
      have hlom : (1 - δ) * ((j + m : ℤ) : ℝ) ≤ S.z (j + m) := by
        have h1 : 1 - δ ≤ S.z (j + m) / ((j + m : ℤ) : ℝ) := by
          have := hdm.1; push_cast at this ⊢; linarith
        exact (le_div_iff₀ hjmpos).mp h1
      have hlom1 : (1 - δ) * ((j + m + 1 : ℤ) : ℝ) ≤ S.z (j + m + 1) := by
        have h1 : 1 - δ ≤ S.z (j + m + 1) / ((j + m + 1 : ℤ) : ℝ) := by
          have := hdm1.1; push_cast at this ⊢; linarith
        exact (le_div_iff₀ hjm1pos).mp h1
      have hhim1 : S.z (j + m + 1) ≤ (1 + δ) * ((j + m + 1 : ℤ) : ℝ) := by
        have h1 : S.z (j + m + 1) / ((j + m + 1 : ℤ) : ℝ) ≤ 1 + δ := by
          have := hdm1.2; push_cast at this ⊢; linarith
        exact (div_le_iff₀ hjm1pos).mp h1
      have hcast1 : ((j + m : ℤ) : ℝ) = (j : ℝ) + (m : ℝ) := by push_cast; ring
      have hcast2 : ((j + m + 1 : ℤ) : ℝ) = (j : ℝ) + (m : ℝ) + 1 := by push_cast; ring
      rw [hcast1] at hlom
      rw [hcast2] at hlom1 hhim1
      have hjm_le : (j : ℝ) + (m : ℝ) ≤ 2 * T + (m : ℝ) := by
        rcases hj with h | h | h
        · have : S.z j ≤ T := (abs_le.mp h).2; nlinarith
        · have : S.z (j + m) ≤ T := (abs_le.mp h).2; nlinarith
        · have : S.z (j + m + 1) ≤ T := (abs_le.mp h).2; nlinarith
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · have hj_le : j ≤ J₂ := by omega
      have hjm_le' : j + m ≤ J₂ := by omega
      have hjm1_le' : j + m + 1 ≤ J₂ := by omega
      have hjneg : (j : ℝ) < 0 := by exact_mod_cast (by omega : j < 0)
      have hjmneg : ((j + m : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : j + m < 0)
      have hjm1neg : ((j + m + 1 : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : j + m + 1 < 0)
      have hd0 := abs_lt.mp (by simpa [Real.dist_eq] using hJ₂ j hj_le)
      have hdm := abs_lt.mp (by simpa [Real.dist_eq] using hJ₂ (j + m) hjm_le')
      have hdm1 := abs_lt.mp (by simpa [Real.dist_eq] using hJ₂ (j + m + 1) hjm1_le')
      have hhi0 : S.z j ≤ (1 - δ) * (j : ℝ) := by
        have hlt : 1 - δ < S.z j / (j : ℝ) := by linarith [hd0.1]
        linarith [(lt_div_iff_of_neg hjneg).mp hlt]
      have hlom : (1 + δ) * ((j + m : ℤ) : ℝ) ≤ S.z (j + m) := by
        have hlt : S.z (j + m) / ((j + m : ℤ) : ℝ) < 1 + δ := by
          have := hdm.2; push_cast at this ⊢; linarith
        linarith [(div_lt_iff_of_neg hjmneg).mp hlt]
      have hhim : S.z (j + m) ≤ (1 - δ) * ((j + m : ℤ) : ℝ) := by
        have hlt : 1 - δ < S.z (j + m) / ((j + m : ℤ) : ℝ) := by
          have := hdm.1; push_cast at this ⊢; linarith
        linarith [(lt_div_iff_of_neg hjmneg).mp hlt]
      have hhim1 : S.z (j + m + 1) ≤ (1 - δ) * ((j + m + 1 : ℤ) : ℝ) := by
        have hlt : 1 - δ < S.z (j + m + 1) / ((j + m + 1 : ℤ) : ℝ) := by
          have := hdm1.1; push_cast at this ⊢; linarith
        linarith [(lt_div_iff_of_neg hjm1neg).mp hlt]
      have hcast1 : ((j + m : ℤ) : ℝ) = (j : ℝ) + (m : ℝ) := by push_cast; ring
      have hcast2 : ((j + m + 1 : ℤ) : ℝ) = (j : ℝ) + (m : ℝ) + 1 := by push_cast; ring
      rw [hcast1] at hlom hhim
      rw [hcast2] at hhim1
      have hneg_le : -((j : ℝ) + (m : ℝ)) ≤ 2 * T + 1 := by
        rcases hj with h | h | h
        · have : -T ≤ S.z j := (abs_le.mp h).1; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        · have : -T ≤ S.z (j + m) := (abs_le.mp h).1; nlinarith
        · have : -T ≤ S.z (j + m + 1) := (abs_le.mp h).1; nlinarith
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith

/-- Weighted unit-gap Riemann sum asymptotic:
`(∑_{j ∈ activeLayers T} sliceVol T (z_j) * (z_{j+1} - z_j)) / ((π²/2) T⁴) → 1`. -/
theorem sum_sliceVol_mul_gap_tendsto (S : FCCStack) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) /
        ((Real.pi ^ 2 / 2) * T ^ 4))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (1 / 4) (ε * Real.pi ^ 2 / 64)
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨T₁, hT₁⟩ := (shift_gap_div_T_small S 0 hηpos).exists_forall_of_atTop
  refine ⟨max (max T₁ 10) (|S.z 0| + 2), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT10 : 10 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTpos : 0 < T := by linarith
  have hvolpos : 0 < (Real.pi ^ 2 / 2) * T ^ 4 := by positivity
  let A := (S.activeLayers_finite T).toFinset
  have h0A : (0 : ℤ) ∈ A := by
    simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith [le_trans (le_max_right _ _) hT]
  have hAne : A.Nonempty := ⟨0, h0A⟩
  let a : ℤ := A.min' hAne
  let b : ℤ := A.max' hAne
  have hA_eq_Icc : A = Finset.Icc a b := by
    ext j
    simp only [Finset.mem_Icc]
    constructor
    · intro hj
      exact ⟨Finset.min'_le A j hj, Finset.le_max' A j hj⟩
    · rintro ⟨haj, hjb⟩
      have haA : |S.z a| ≤ T := by simpa [A] using Finset.min'_mem A hAne
      have hbA : |S.z b| ≤ T := by simpa [A] using Finset.max'_mem A hAne
      have h1 : S.z a ≤ S.z j := S.z_strictMono.monotone haj
      have h2 : S.z j ≤ S.z b := S.z_strictMono.monotone hjb
      simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, abs_le]
      exact ⟨by linarith [(abs_le.mp haA).1], by linarith [(abs_le.mp hbA).2]⟩
  have hcell_err : ∀ j ∈ Finset.Icc a b,
      |sliceVol T (S.z j) * (S.z (j + 1) - S.z j) -
        ∫ u in (S.z j)..(S.z (j + 1)), sliceVol T u| ≤
      |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| * (η * T) +
      (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then ((4 * Real.pi / 3) * T ^ 3) * (η * T) else 0) := by
    intro j hj
    have hjA : |S.z j| ≤ T := by
      have : j ∈ A := by rw [hA_eq_Icc]; exact hj
      simpa [A] using this
    have hgap_pos : 0 ≤ S.z (j + 1) - S.z j :=
      sub_nonneg.mpr (S.z_strictMono (by omega : j < j + 1)).le
    have hgap_le : S.z (j + 1) - S.z j ≤ η * T := by
      have := hT₁ T hT1 j (Or.inl hjA)
      simpa using this
    have hle : S.z j ≤ S.z (j + 1) := by linarith
    have hint : IntervalIntegrable (sliceVol T) volume (S.z j) (S.z (j + 1)) := by
      unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hconst : sliceVol T (S.z j) * (S.z (j + 1) - S.z j) =
        ∫ _u in (S.z j)..(S.z (j + 1)), sliceVol T (S.z j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint]
    have hbound : ∀ u ∈ Set.Icc (S.z j) (S.z (j + 1)),
        |sliceVol T (S.z j) - sliceVol T u| ≤
          |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| +
            (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then (4 * Real.pi / 3) * T ^ 3 else 0) := by
      intro u hu
      by_cases hstrad : S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1)
      · rw [if_pos hstrad]
        have h1 : |sliceVol T (S.z j) - sliceVol T u| ≤ (4 * Real.pi / 3) * T ^ 3 := by
          have ha1 := sliceVol_nonneg T (S.z j)
          have ha2 := sliceVol_le_max (z := S.z j) hTpos.le
          have hb1 := sliceVol_nonneg T u
          have hb2 := sliceVol_le_max (z := u) hTpos.le
          rw [abs_le]; constructor <;> linarith
        linarith [abs_nonneg (sliceVol T (S.z (j + 1)) - sliceVol T (S.z j))]
      · rw [if_neg hstrad, add_zero]
        by_cases hj0 : 0 ≤ S.z j
        · have hu0 : 0 ≤ u := le_trans hj0 hu.1
          have h1 : sliceVol T (S.z (j + 1)) ≤ sliceVol T u := sliceVol_antitone_nonneg hu0 hu.2
          have h2 : sliceVol T u ≤ sliceVol T (S.z j) := sliceVol_antitone_nonneg hj0 hu.1
          rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · push Not at hj0
          have hj10 : S.z (j + 1) ≤ 0 := by
            by_contra hpos; push Not at hpos
            exact hstrad ⟨hj0.le, hpos.le⟩
          have hu0 : u ≤ 0 := le_trans hu.2 hj10
          have h1 : sliceVol T (S.z j) ≤ sliceVol T u := by
            rw [← sliceVol_even T (S.z j), ← sliceVol_even T u]
            exact sliceVol_antitone_nonneg (by linarith) (by linarith [hu.1])
          have h2 : sliceVol T u ≤ sliceVol T (S.z (j + 1)) := by
            rw [← sliceVol_even T u, ← sliceVol_even T (S.z (j + 1))]
            exact sliceVol_antitone_nonneg (by linarith) (by linarith [hu.2])
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
          linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := S.z j) (b := S.z (j + 1))
      (C := |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| +
        (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then (4 * Real.pi / 3) * T ^ 3 else 0))
      (f := fun u => sliceVol T (S.z j) - sliceVol T u)
      (fun u hu => by
        rw [Set.uIoc_of_le hle] at hu
        exact hbound u ⟨hu.1.le, hu.2⟩)
    simp only [Real.norm_eq_abs, abs_of_nonneg hgap_pos] at hnorm
    have hCnn : 0 ≤ |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| +
        (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then (4 * Real.pi / 3) * T ^ 3 else 0) := by
      split_ifs <;> positivity
    calc |∫ u in S.z j..S.z (j + 1), (sliceVol T (S.z j) - sliceVol T u)|
        ≤ (|sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| +
            (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then (4 * Real.pi / 3) * T ^ 3 else 0)) *
            (S.z (j + 1) - S.z j) := hnorm
      _ ≤ (|sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| +
            (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then (4 * Real.pi / 3) * T ^ 3 else 0)) *
            (η * T) := mul_le_mul_of_nonneg_left hgap_le hCnn
      _ = |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| * (η * T) +
            (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then ((4 * Real.pi / 3) * T ^ 3) * (η * T) else 0) := by
          split_ifs <;> ring
  have hint_sum : ∑ j ∈ Finset.Icc a b, ∫ u in (S.z j)..(S.z (j + 1)), sliceVol T u =
      ∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u := by
    have hab : a ≤ b := Finset.min'_le A b (Finset.max'_mem A hAne)
    have hgen : ∀ (n : ℕ) (a : ℤ),
        ∑ k ∈ Finset.range n, ∫ u in (S.z (a + k))..(S.z (a + k + 1)), sliceVol T u =
          ∫ u in (S.z a)..(S.z (a + n)), sliceVol T u := by
      intro n
      induction n with
      | zero => intro a; simp
      | succ n ih =>
        intro a
        rw [Finset.sum_range_succ, ih]
        have hcast : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
        rw [hcast]
        exact intervalIntegral.integral_add_adjacent_intervals
          (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)
          (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)
    have hsum_eq : ∑ j ∈ Finset.Icc a b, ∫ u in (S.z j)..(S.z (j + 1)), sliceVol T u =
        ∑ k ∈ Finset.range ((b - a + 1).toNat),
          ∫ u in (S.z (a + k))..(S.z (a + k + 1)), sliceVol T u := by
      refine (Finset.sum_bij (fun (k : ℕ) _ => a + (k : ℤ)) ?_ ?_ ?_ ?_).symm
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨(j - a).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro k _; ring_nf
    rw [hsum_eq, hgen]
    have hba : a + ((b - a + 1).toNat : ℤ) = b + 1 := by omega
    rw [hba]
  have haA : |S.z a| ≤ T := by simpa [A] using Finset.min'_mem A hAne
  have hbA : |S.z b| ≤ T := by simpa [A] using Finset.max'_mem A hAne
  have hza_ge : -T ≤ S.z a := (abs_le.mp haA).1
  have hzb1_gt : T < S.z (b + 1) := by
    by_contra hle; push Not at hle
    have hmem : b + 1 ∈ A := by
      simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, abs_le]
      exact ⟨le_trans (abs_le.mp hbA).1 (S.z_strictMono (by omega : b < b + 1)).le, hle⟩
    have := Finset.le_max' A (b + 1) hmem
    omega
  have hza_sub_lt : S.z (a - 1) < -T := by
    by_contra hge; push Not at hge
    have hmem : a - 1 ∈ A := by
      simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, abs_le]
      exact ⟨hge, le_trans (S.z_strictMono (by omega : a - 1 < a)).le (abs_le.mp haA).2⟩
    have := Finset.min'_le A (a - 1) hmem
    omega
  have hza_le : S.z a - (-T) ≤ η * T := by
    have hgap := hT₁ T hT1 (a - 1) (Or.inr (Or.inr (by simpa [sub_add_cancel] using haA)))
    simp only [Nat.cast_zero, add_zero, sub_add_cancel] at hgap
    linarith
  have hint_diff : |(∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u) - (Real.pi ^ 2 / 2) * T ^ 4| ≤
      ((4 * Real.pi / 3) * T ^ 3) * (η * T) := by
    rw [← integral_sliceVol hTpos.le]
    have h1 : ∫ u in (-T)..(S.z (b + 1)), sliceVol T u =
        (∫ u in (-T)..(S.z a), sliceVol T u) + ∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have h2 : ∫ u in (-T)..(S.z (b + 1)), sliceVol T u =
        (∫ u in (-T)..T, sliceVol T u) + ∫ u in T..(S.z (b + 1)), sliceVol T u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by unfold sliceVol; exact Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have hright0 : ∫ u in T..(S.z (b + 1)), sliceVol T u = 0 := by
      have hcongr : ∫ u in T..(S.z (b + 1)), sliceVol T u =
          ∫ _u in T..(S.z (b + 1)), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hzb1_gt.le] at hu
        exact sliceVol_eq_zero_of_abs_ge hTpos.le (by rw [abs_of_nonneg (le_trans hTpos.le hu.1)]; exact hu.1)
      rw [hcongr, intervalIntegral.integral_zero]
    have hdiff_eq : (∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u) - ∫ u in (-T)..T, sliceVol T u =
        -(∫ u in (-T)..(S.z a), sliceVol T u) := by linarith
    rw [hdiff_eq, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := S.z a)
      (C := (4 * Real.pi / 3) * T ^ 3) (f := sliceVol T)
      (fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sliceVol_nonneg T u)]
        exact sliceVol_le_max hTpos.le)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hza_ge)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hza_le (by positivity))
  have hstrad_sum :
      ∑ j ∈ Finset.Icc a b,
        (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then ((4 * Real.pi / 3) * T ^ 3) * (η * T) else 0) ≤
      2 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) := by
    let F0 := (Finset.Icc a b).filter (fun j => S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1))
    have hcard : F0.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hdiff1 : ∀ j₁ ∈ F0, ∀ j₂ ∈ F0, j₂ ≤ j₁ + 1 := by
        intro j₁ hj₁ j₂ hj₂
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        by_contra hbad; push Not at hbad
        have hlt : S.z (j₁ + 1) < S.z j₂ := S.z_strictMono (by omega)
        linarith
      have hne : F0.Nonempty := Finset.card_pos.mp (by omega)
      let m := F0.min' hne
      have hm : m ∈ F0 := Finset.min'_mem F0 hne
      have hsub : F0 ⊆ Finset.Icc m (m + 1) := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le F0 j hj, hdiff1 m hm j hj⟩
      have hle2 := Finset.card_le_card hsub
      rw [Int.card_Icc] at hle2
      omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have htotal_err :
      |(∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) - (Real.pi ^ 2 / 2) * T ^ 4| ≤
        5 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) := by
    rw [hA_eq_Icc]
    have h1 : |(∑ j ∈ Finset.Icc a b, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) -
        ∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u| ≤
        4 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) := by
      rw [← hint_sum, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.Icc a b,
              (sliceVol T (S.z j) * (S.z (j + 1) - S.z j) -
                ∫ u in (S.z j)..(S.z (j + 1)), sliceVol T u)|
          ≤ ∑ j ∈ Finset.Icc a b,
              |sliceVol T (S.z j) * (S.z (j + 1) - S.z j) -
                ∫ u in (S.z j)..(S.z (j + 1)), sliceVol T u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc a b,
              (|sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)| * (η * T) +
                if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then ((4 * Real.pi / 3) * T ^ 3) * (η * T) else 0) :=
              Finset.sum_le_sum hcell_err
        _ = (∑ j ∈ Finset.Icc a b, |sliceVol T (S.z (j + 1)) - sliceVol T (S.z j)|) * (η * T) +
            ∑ j ∈ Finset.Icc a b,
              (if S.z j ≤ 0 ∧ 0 ≤ S.z (j + 1) then ((4 * Real.pi / 3) * T ^ 3) * (η * T) else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (2 * ((4 * Real.pi / 3) * T ^ 3)) * (η * T) +
            2 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) :=
              add_le_add (mul_le_mul_of_nonneg_right (sum_abs_sliceVol_step_le S hTpos.le a b) (by positivity))
                hstrad_sum
        _ = 4 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) := by ring
    calc |(∑ j ∈ Finset.Icc a b, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) - (Real.pi ^ 2 / 2) * T ^ 4|
        = |((∑ j ∈ Finset.Icc a b, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) -
              ∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u) +
            ((∫ u in (S.z a)..(S.z (b + 1)), sliceVol T u) - (Real.pi ^ 2 / 2) * T ^ 4)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) + ((4 * Real.pi / 3) * T ^ 3) * (η * T) :=
          add_le_add h1 hint_diff
      _ = 5 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) := by ring
  rw [Real.dist_eq, div_sub_one hvolpos.ne', abs_div, abs_of_pos hvolpos, div_lt_iff₀ hvolpos]
  have hηle : η ≤ ε * Real.pi ^ 2 / 64 := min_le_right _ _
  have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_ge3 : 3 < Real.pi := Real.pi_gt_three
  have hT4pos : 0 < T ^ 4 := by positivity
  have hnum : 5 * (((4 * Real.pi / 3) * T ^ 3) * (η * T)) ≤ (20 * Real.pi / 3) * η * T ^ 4 := by
    ring_nf; exact le_rfl
  have hcoef : (20 * Real.pi / 3) * η < ε * (Real.pi ^ 2 / 2) := by
    have h1 : (20 * Real.pi / 3) * (ε * Real.pi ^ 2 / 64) < ε * (Real.pi ^ 2 / 2) := by
      have : 20 * Real.pi / (3 * 64) < 1 / 2 := by linarith
      have hpos : 0 < ε * Real.pi ^ 2 := by positivity
      nlinarith
    have h2 : (20 * Real.pi / 3) * η ≤ (20 * Real.pi / 3) * (ε * Real.pi ^ 2 / 64) :=
      mul_le_mul_of_nonneg_left hηle (by positivity)
    linarith
  nlinarith

/-- For any fixed `m : ℕ`, the slice-volume weighted average of `z_{j+m} - z_j` converges to `m`. -/
theorem weighted_gap_tendsto (S : FCCStack) (m : ℕ) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j) * (S.z (j + m) - S.z j)) /
        (∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j)))
      atTop (nhds (m : ℝ)) := by
  suffices hnum : Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j) * (S.z (j + m) - S.z j)) /
        ((Real.pi ^ 2 / 2) * T ^ 4))
      atTop (nhds (m : ℝ)) by
    have hdiv := hnum.div (sum_sliceVol_tendsto S) one_ne_zero
    simp only [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hvol : ((Real.pi ^ 2 / 2) * T ^ 4) ≠ 0 := by positivity
    exact div_div_div_cancel_right₀ hvol _ _
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self, mul_zero, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds
  | succ m ih =>
    have hshift_tendsto : Tendsto (fun T : ℝ =>
        (∑ j ∈ (S.activeLayers_finite T).toFinset,
          sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m))) /
        ((Real.pi ^ 2 / 2) * T ^ 4))
        atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η : ℝ := min (1 / 4) (ε * Real.pi ^ 2 / (64 * ((m : ℝ) + 1)))
      have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (sum_sliceVol_mul_gap_tendsto S) (ε / 2) (by linarith)
      obtain ⟨T₂, hT₂⟩ := (shift_gap_div_T_small S m hηpos).exists_forall_of_atTop
      refine ⟨max (max T₁ T₂) (max 10 (|S.z 0| + 2)), fun T hT => ?_⟩
      have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
      have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
      have hT10 : 10 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      have hTpos : 0 < T := by linarith
      have hvolpos : 0 < (Real.pi ^ 2 / 2) * T ^ 4 := by positivity
      let A := (S.activeLayers_finite T).toFinset
      have h0A : (0 : ℤ) ∈ A := by
        simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        linarith [le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hT]
      have hAne : A.Nonempty := ⟨0, h0A⟩
      let a : ℤ := A.min' hAne
      let b : ℤ := A.max' hAne
      let I := Finset.Icc (a - m) (b + m)
      have hA_sub_I : A ⊆ I := fun j hj => by
        simp only [I, Finset.mem_Icc]
        exact ⟨by linarith [Finset.min'_le A j hj], by linarith [Finset.le_max' A j hj]⟩
      have hsum1 : ∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m)) =
          ∑ j ∈ I, sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m)) := by
        refine Finset.sum_subset hA_sub_I fun j _ hjnot => ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hjnot
        rw [sliceVol_eq_zero_of_abs_ge hTpos.le hjnot.le, zero_mul]
      have hsum2 : ∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + 1) - S.z j) =
          ∑ j ∈ I, sliceVol T (S.z (j + m)) * (S.z (j + m + 1) - S.z (j + m)) := by
        have hbij : ∑ j ∈ I, sliceVol T (S.z (j + m)) * (S.z (j + m + 1) - S.z (j + m)) =
            ∑ k ∈ Finset.Icc a (b + 2 * m), sliceVol T (S.z k) * (S.z (k + 1) - S.z k) := by
          refine Finset.sum_bij (fun j _ => j + (m : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj; simp only [I, Finset.mem_Icc] at hj ⊢; omega
          · intro _ _ _ _ h; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k - m, by simp only [I, Finset.mem_Icc]; omega, by omega⟩
          · intro _ _; rfl
        rw [hbij]
        refine Finset.sum_subset (fun j hj => ?_) fun j _ hjnot => ?_
        · simp only [Finset.mem_Icc]
          exact ⟨Finset.min'_le A j hj, by linarith [Finset.le_max' A j hj]⟩
        · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hjnot
          rw [sliceVol_eq_zero_of_abs_ge hTpos.le hjnot.le, zero_mul]
      have hdiff_sum :
          |(∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m))) -
            (∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + 1) - S.z j))| ≤
          2 * (m : ℝ) * ((4 * Real.pi / 3) * T ^ 3) * (η * T) := by
        rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
        calc |∑ j ∈ I, (sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m)) -
                sliceVol T (S.z (j + m)) * (S.z (j + m + 1) - S.z (j + m)))|
            ≤ ∑ j ∈ I, |sliceVol T (S.z j) - sliceVol T (S.z (j + m))| *
                (S.z (j + m + 1) - S.z (j + m)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (S.z_strictMono (by omega)).le)]
          _ ≤ ∑ j ∈ I, |sliceVol T (S.z (j + m)) - sliceVol T (S.z j)| * (η * T) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_sub_comm]
              by_cases hzero : |S.z j| ≤ T ∨ |S.z (j + m)| ≤ T
              · have hgap := hT₂ T hT2 j (by rcases hzero with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
                exact mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
              · push Not at hzero
                rw [sliceVol_eq_zero_of_abs_ge hTpos.le hzero.2.le,
                    sliceVol_eq_zero_of_abs_ge hTpos.le hzero.1.le, sub_self, abs_zero, zero_mul, zero_mul]
          _ = (∑ j ∈ I, |sliceVol T (S.z (j + m)) - sliceVol T (S.z j)|) * (η * T) := by
              rw [← Finset.sum_mul]
          _ ≤ 2 * (m : ℝ) * ((4 * Real.pi / 3) * T ^ 3) * (η * T) :=
              mul_le_mul_of_nonneg_right (sum_abs_sliceVol_shift_le S hTpos.le m (a - m) (b + m)) (by positivity)
      have herr1 := hT₁ T hT1
      rw [Real.dist_eq] at herr1 ⊢
      have herr2 : |(∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m))) /
            ((Real.pi ^ 2 / 2) * T ^ 4) -
          (∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) /
            ((Real.pi ^ 2 / 2) * T ^ 4)| < ε / 2 := by
        rw [← sub_div, abs_div, abs_of_pos hvolpos, div_lt_iff₀ hvolpos]
        have hηle : η ≤ ε * Real.pi ^ 2 / (64 * ((m : ℝ) + 1)) := min_le_right _ _
        have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
        have hpi_ge3 : 3 < Real.pi := Real.pi_gt_three
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hT4pos : 0 < T ^ 4 := by positivity
        have h1 : (m : ℝ) * η ≤ ε * Real.pi ^ 2 / 64 := by
          have : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          calc (m : ℝ) * η
              ≤ (m : ℝ) * (ε * Real.pi ^ 2 / (64 * ((m : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hηle hm0
            _ = ((m : ℝ) / ((m : ℝ) + 1)) * (ε * Real.pi ^ 2 / 64) := by
                have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hm1]
            _ ≤ 1 * (ε * Real.pi ^ 2 / 64) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = ε * Real.pi ^ 2 / 64 := one_mul _
        have h2 : 2 * (m : ℝ) * ((4 * Real.pi / 3) * T ^ 3) * (η * T) =
            (8 * Real.pi / 3) * ((m : ℝ) * η) * T ^ 4 := by ring
        rw [h2] at hdiff_sum
        have h3 : (8 * Real.pi / 3) * (ε * Real.pi ^ 2 / 64) < (ε / 2) * (Real.pi ^ 2 / 2) := by
          have : 8 * Real.pi / (3 * 64) < 1 / 4 := by linarith
          have hpos : 0 < ε * Real.pi ^ 2 := by positivity
          nlinarith
        have h4 : (8 * Real.pi / 3) * ((m : ℝ) * η) ≤ (8 * Real.pi / 3) * (ε * Real.pi ^ 2 / 64) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith
      have hsplit_abs :
          (∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m))) /
              ((Real.pi ^ 2 / 2) * T ^ 4) - 1 =
          ((∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + m + 1) - S.z (j + m))) /
              ((Real.pi ^ 2 / 2) * T ^ 4) -
            (∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) /
              ((Real.pi ^ 2 / 2) * T ^ 4)) +
          ((∑ j ∈ A, sliceVol T (S.z j) * (S.z (j + 1) - S.z j)) /
              ((Real.pi ^ 2 / 2) * T ^ 4) - 1) := by ring
      rw [hsplit_abs]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hadd := ih.add hshift_tendsto
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl]
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : j + ((m + 1 : ℕ) : ℤ) = j + (m : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    ring

end D4LayerOptimality

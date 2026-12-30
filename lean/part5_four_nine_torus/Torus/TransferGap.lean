-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.Transfer
public import Torus.Nine

/-! # From the Euclidean gap to the four- and nine-point translate criteria -/

@[expose] public section
noncomputable section

namespace Torus.Transfer

open MeasureTheory ComplexConjugate
open scoped RealInnerProductSpace ENNReal

def DualVector (v : V) := ∀ z : Period, ∃ k : ℤ, ⟪v, z.val⟫ = (k : ℝ)

theorem annihilate {m : ℕ} {Q : Rotation} {p : Fin m → V}
    (h : UnitGap (rotated Q p)) (v : V) (hd : DualVector v)
    (hpos : 0 < ‖v‖ ^ 2) (hlt : ‖v‖ ^ 2 < scale m ^ 2) :
    ∑ i, phase ((scale m)⁻¹ • v) (p i) = 0 := by
  let ξ := Q ((scale m)⁻¹ • v)
  have hm := scale_pos m
  have hn : ‖ξ‖ = (scale m)⁻¹ * ‖v‖ := by
    unfold ξ
    rw [Q.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
  have h₀ : ξ ≠ 0 := norm_pos_iff.mp (by
    rw [hn]
    exact mul_pos (inv_pos.mpr hm) (by nlinarith [norm_nonneg v]))
  have h₁ : ‖ξ‖ < 1 := by
    rw [hn, inv_mul_lt_iff₀ hm, mul_one]
    nlinarith [norm_nonneg v]
  have hint (z : Period) : ∃ n : ℤ, ⟪ξ, Q (gamma m z)⟫ = (n : ℝ) := by
    obtain ⟨n, hn'⟩ := hd z
    refine ⟨n, ?_⟩
    unfold ξ gamma
    rw [Q.inner_map_map, real_inner_smul_left, real_inner_smul_right,
      inv_mul_cancel_left₀ hm.ne', hn']
  simpa only [phase, ξ, Q.inner_map_map] using gap_character h ξ h₀ h₁ hint

def sign (b : Bool) : ℝ := if b then -1 else 1
def axis (i : I4) (b : Bool) : V := EuclideanSpace.single i (sign b)
def pair (i j : I4) (s t : Bool) := axis i s + axis j t

theorem inner_axis (i : I4) (b : Bool) (v : V) :
    ⟪axis i b, v⟫ = sign b * v i := by simp [axis, EuclideanSpace.inner_single_left]

theorem pair_dual (i j : I4) (s t : Bool) : DualVector (pair i j s t) := by
  intro z
  obtain ⟨a, ha⟩ := z.property.2 i
  obtain ⟨b, hb⟩ := z.property.2 j
  obtain ⟨c, hc⟩ := z.property.1 0
  rw [pair, inner_add_left, inner_axis, inner_axis]
  cases s <;> cases t <;> simp [sign]
  · exact ⟨a + b + c, by push_cast; linarith⟩
  · exact ⟨a - b, by push_cast; linarith⟩
  · exact ⟨b - a, by push_cast; linarith⟩
  · exact ⟨-(a + b + c), by push_cast; linarith⟩

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

theorem pair_sq {i j : I4} (h : i ≠ j) (s t : Bool) :
    ‖pair i j s t‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [pair, inner_add_left, inner_axis]
  simp [axis, EuclideanSpace.single, h, h.symm, sign_sq, one_add_one_eq_two]

theorem double_sq (i : I4) : ‖pair i i false false‖ ^ 2 = 4 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [pair, inner_add_left, inner_axis]
  norm_num [axis, EuclideanSpace.single, sign]

def signFrequency (s : I4 → Bool) : V := pair 0 1 (s 0) (s 1) + pair 2 3 (s 2) (s 3)

theorem signs_dual (s : I4 → Bool) : DualVector (signFrequency s) := by
  intro z
  obtain ⟨a, ha⟩ := pair_dual 0 1 (s 0) (s 1) z
  obtain ⟨b, hb⟩ := pair_dual 2 3 (s 2) (s 3) z
  exact ⟨a + b, by rw [signFrequency, inner_add_left, ha, hb, Int.cast_add]⟩

theorem signs_sq (s : I4 → Bool) : ‖signFrequency s‖ ^ 2 = 4 := by
  rw [signFrequency, norm_add_sq_real, pair_sq (by decide), pair_sq (by decide)]
  simp only [pair, inner_add_left, inner_axis]
  norm_num [axis, EuclideanSpace.single, PiLp.single_apply]

def rawPhase (m : ℕ) (p : V) (i : I4) : ℂ :=
  Complex.exp (((2 * Real.pi * (p i / scale m) : ℝ) : ℂ) * Complex.I)

theorem axis_phase (m : ℕ) (p : V) (i : I4) (b : Bool) :
    phase ((scale m)⁻¹ • axis i b) p = Torus.phase b (rawPhase m p i) := by
  rw [phase, Real.fourierChar_apply, real_inner_smul_left, inner_axis]
  cases b
  · simp [Torus.phase, rawPhase, sign, div_eq_inv_mul]
  · simp [Torus.phase, rawPhase, sign, ← Complex.exp_conj, div_eq_inv_mul, map_ofNat]

theorem phase_plus (u v x : V) : phase (u + v) x = phase u x * phase v x := by
  simp only [phase, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem project_cases' (m : ℕ) (p : V) :
    (projectPoint m p).val = rawPhase m p ∨ (projectPoint m p).val = -rawPhase m p :=
  Torus.project_cases _ _

theorem torusPhase_neg (b : Bool) (z : ℂ) : Torus.phase b (-z) = -Torus.phase b z := by
  cases b <;> simp [Torus.phase]

theorem pair_phase (m : ℕ) (p : V) (i j : I4) (s t : Bool) :
    phase ((scale m)⁻¹ • pair i j s t) p =
    Torus.phase s ((projectPoint m p).val i) * Torus.phase t ((projectPoint m p).val j) := by
  rw [pair, smul_add, phase_plus, axis_phase, axis_phase]
  rcases project_cases' m p with he | he <;> simp [he, torusPhase_neg]

def PairSums {m : ℕ} (x : Fin m → Point) : Prop :=
  ∀ i j : I4, i ≠ j → ∀ s t : Bool,
    ∑ k, Torus.phase s ((x k).val i) * Torus.phase t ((x k).val j) = 0

theorem gap_pairs {m : ℕ} (hm : Valid m) {p : Fin m → V} {Q : Rotation}
    (h : UnitGap (rotated Q p)) : PairSums (projectPoint m ∘ p) := by
  intro i j hij s t
  have hl : (2 : ℝ) < scale m ^ 2 := by
    rcases hm with rfl | rfl <;> norm_num [scale, Real.sq_sqrt]
  have he := annihilate h _ (pair_dual i j s t) (by rw [pair_sq hij]; norm_num)
    (by rwa [pair_sq hij])
  simpa only [pair_phase, Function.comp_apply] using he

theorem empirical_complex (x : Fin 9 → Point) (f : Point → ℂ)
    (h : ∑ i, f (x i) = 0) : ∫ a, f a ∂empirical x = 0 := by
  unfold empirical
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ← Finset.smul_sum, h, smul_zero]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by finiteness)

theorem gap_quadrature {p : Fin 9 → V} {Q : Rotation} (h : UnitGap (rotated Q p)) :
    Quadrature (empirical (projectPoint 9 ∘ p)) := by
  have hl : (4 : ℝ) < scale 9 ^ 2 := by norm_num [scale, Real.sq_sqrt]
  constructor
  · intro i
    apply empirical_complex
    have he := annihilate h _ (pair_dual i i false false)
      (by rw [double_sq]; norm_num) (by rwa [double_sq])
    simpa only [pair_phase, Function.comp_apply, pow_two, Torus.phase, Bool.false_eq_true,
      ↓reduceIte] using he
  · intro i j hij s t
    exact empirical_complex _ _ (gap_pairs (Or.inl rfl) h i j hij s t)
  · intro s
    apply empirical_complex
    have he := annihilate h _ (signs_dual s) (by rw [signs_sq]; norm_num) (by rwa [signs_sq])
    simpa only [signFrequency, smul_add, phase_plus, pair_phase, Function.comp_apply, Fin.prod_univ_four,
      mul_assoc] using he

theorem nine_of_quadrature (x : Fin 9 → Point) (hq : Quadrature (empirical x)) :
    IsNineTranslate x := by
  have hz (i j : Fin 9) (hne : i ≠ j) : test (x i) (x j) = 0 := by
    have h := (test_avg hq.twoShell (x i)).value
    rw [empirical_integral, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), test_self] at h
    have hs : ∑ k ∈ Finset.univ.erase i, 1 / 9 * test (x i) (x k) = 0 := by linarith
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) (test_nonneg (x i) (x k)))).mp hs j
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hi : Function.Injective x := by
    intro i j he
    by_contra hne
    have hh := hz i j hne
    rw [he, test_self] at hh
    norm_num at hh
  exact Clique.classify x hi hz

theorem rotate_congruent {m : ℕ} (Q : Rotation) {p : Fin m → V}
    (h : Congruent (exactList p)) : Congruent (rotated Q p) := by
  obtain ⟨U, v, e, he⟩ := h
  refine ⟨U.trans Q, Q v, e, fun z => ?_⟩
  change Q ((exactList p).pt (e z)) = _
  rw [he, map_add]
  rfl

theorem exactGap_nine (lift : ∀ p : Fin 9 → V,
    IsNineTranslate (projectPoint 9 ∘ p) → Congruent (exactList p)) : ExactGap 9 :=
  fun Q p h => rotate_congruent Q (lift p (nine_of_quadrature _ (gap_quadrature h)))

/-! ## Four-point quadrature

The four columns form an orthogonal basis. Expanding a conjugate column
against that basis shows that the square of each entry is constant down
its column. The orthogonal rows therefore give balanced signs. -/

theorem entry_unit (x : Point) (k : I4) : x.val k * conj (x.val k) = 1 := rel_self x k

theorem row_orthogonality {x : I4 → Point} (h : PairSums x) (i j : I4) :
    ∑ k, (x i).val k * conj ((x j).val k) = if i = j then 4 else 0 := by
  let M : Matrix I4 I4 ℂ := Matrix.of fun i k => (x i).val k
  let N : Matrix I4 I4 ℂ := Matrix.of fun k i => conj ((x i).val k) / 4
  have hl : N * M = 1 := by
    ext k l
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, div_mul_eq_mul_div,
      ← Finset.sum_div, Matrix.one_apply]
    by_cases hkl : k = l
    · subst l
      simp [mul_comm (conj _), entry_unit, I4]
    · have he : ∑ i, conj ((x i).val k) * (x i).val l = 0 := h k l hkl true false
      simp [he, hkl]
  have hr : M * N = 1 := mul_eq_one_comm.mp hl
  have he := congrArg (fun B : Matrix I4 I4 ℂ => B i j) hr
  simp only [Matrix.mul_apply, M, N, Matrix.of_apply, ← mul_div_assoc,
    ← Finset.sum_div, Matrix.one_apply] at he
  rw [(div_eq_iff (by norm_num : (4 : ℂ) ≠ 0)).mp he]
  split <;> simp

theorem constant_square {x : I4 → Point} (h : PairSums x) (i k : I4) :
    (x i).val k ^ 2 * 4 = ∑ j, (x j).val k * (x j).val k := by
  let z := fun j k => (x j).val k
  have col (l : I4) (hne : l ≠ k) : ∑ j, z j k * z j l = 0 := h k l hne.symm false false
  have e : z i k * 4 = (∑ j, z j k * z j k) * conj (z i k) := by
    calc
      _ = ∑ j, z j k * ∑ l, z j l * conj (z i l) := by
        simp only [z, row_orthogonality h, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      _ = ∑ l, (∑ j, z j k * z j l) * conj (z i l) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_eq_single k (fun l _ hne => by rw [col l hne, zero_mul])
        (by simp)
  change z i k ^ 2 * 4 = ∑ j, z j k * z j k
  rw [sq, mul_assoc, e, mul_left_comm, show z i k * conj (z i k) = 1 from entry_unit _ _,
    mul_one]

theorem relative_sign {x : I4 → Point} (h : PairSums x) (i j k : I4) :
    rel (x j) (x i) k = 1 ∨ rel (x j) (x i) k = -1 := by
  have hsq : (x i).val k ^ 2 = (x j).val k ^ 2 :=
    mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
      ((constant_square h i k).trans (constant_square h j k).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · left
    rw [rel, he, entry_unit]
  · right
    rw [rel, he, neg_mul, entry_unit]

theorem positive_signs {v : I4 → ℂ} (hs : ∀ k, v k = 1 ∨ v k = -1)
    (hz : ∑ i, v i = 0) (h₀ : v 0 = 1) :
    ∃ k : I4, k ≠ 0 ∧ ∀ i, v i = (fourSign k i : ℂ) := by
  rw [Fin.sum_univ_four] at hz
  rcases hs 1 with h₁ | h₁ <;> rcases hs 2 with h₂ | h₂ <;>
    rcases hs 3 with h₃ | h₃ <;> norm_num [h₀, h₁, h₂, h₃] at hz
  · refine ⟨1, by decide, ?_⟩
    intro i
    fin_cases i <;> norm_num [h₀, h₁, h₂, h₃, fourSign]
  · refine ⟨2, by decide, ?_⟩
    intro i
    fin_cases i <;> norm_num [h₀, h₁, h₂, h₃, fourSign]
  · refine ⟨3, by decide, ?_⟩
    intro i
    fin_cases i <;> norm_num [h₀, h₁, h₂, h₃, fourSign]

theorem rel_mul (x y : Point) (i : I4) : rel y x i * y.val i = x.val i := by
  rw [rel, mul_right_comm, mul_assoc, entry_unit, mul_one]

theorem four_of_pairs (x : I4 → Point) (h : PairSums x) : IsFourTranslate x := by
  apply (isFourTranslate_iff_pairwise x).mpr
  intro i j hij
  have hs := relative_sign h i j
  have hz : ∑ k, rel (x j) (x i) k = 0 := (row_orthogonality h i j).trans (by simp [hij])
  rcases hs 0 with h₀ | h₀
  · obtain ⟨k, hk, he⟩ := positive_signs hs hz h₀
    refine ⟨k, hk, Subtype.ext ?_⟩
    funext l
    exact (rel_mul (x i) (x j) l).symm.trans (congrArg (· * (x j).val l) (he l))
  · obtain ⟨k, -, he⟩ := positive_signs (v := fun l => -rel (x j) (x i) l)
      (fun l => by rcases hs l with hl | hl <;> simp [hl])
      (by rw [Finset.sum_neg_distrib, hz, neg_zero]) (by simp [h₀])
    exfalso
    apply no_opposite (fourTranslate (x j) k) (x i)
    funext l
    change (x i).val l = -((fourSign k l : ℂ) * (x j).val l)
    rw [← he, neg_mul, neg_neg, rel_mul]

theorem exactGap_four (lift : ∀ p : Fin 4 → V,
    IsFourTranslate (projectPoint 4 ∘ p) → Congruent (exactList p)) : ExactGap 4 :=
  fun Q p h => rotate_congruent Q (lift p (four_of_pairs _ (gap_pairs (Or.inr rfl) h)))

theorem theorem3_of_lifts (G : GTheorem2) (L : LocalTheorem) (K : KissingBound)
    (lift₉ : ∀ p : Fin 9 → V, IsNineTranslate (projectPoint 9 ∘ p) → Congruent (exactList p))
    (lift₄ : ∀ p : Fin 4 → V, IsFourTranslate (projectPoint 4 ∘ p) → Congruent (exactList p))
    (H : ∀ m, Valid m → ExactComparison m) : Theorem3 := by
  refine theorem3_of_exact G L K ?_ H
  intro m hm
  rcases hm with rfl | rfl
  · exact exactGap_nine lift₉
  · exact exactGap_four lift₄

end Torus.Transfer

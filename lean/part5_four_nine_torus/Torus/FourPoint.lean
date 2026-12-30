-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements

public import Torus.Four

/-!
# The four-point clause of Theorem 1

The two products in W have a sharp lower bound on their geometric mean.
Equality leaves precisely the three nontrivial differences of the four-point
subgroup. This gives a simultaneous minimum for all twelve ordered pairs.
-/

@[expose] public section
noncomputable section
namespace Torus

open scoped Real
open ComplexConjugate

variable {q b : ℝ}

/-- The minimum of W on the cosine cube. -/
def fourW (q : ℝ) : ℝ := 2 * (p q 1 * p q (-1)) ^ 2

private lemma pair_bound (hq : 0 < q) (hq1 : q < 1) {c : ℝ} (hc : |c| ≤ 1) :
    p q 1 * p q (-1) ≤ p q c * p q (-c) ∧
    (p q c * p q (-c) = p q 1 * p q (-1) ↔ |c| = 1) := by
  have h := Theta.paired_product_min hq hq1 hc
  have h1 := (Theta.paired_product_min hq hq1 (c := 1) (by norm_num)).2.mpr (by norm_num)
  unfold p
  rw [h1]
  exact h

/-- Part V.6, the arithmetic-geometric mean step and its coordinatewise equality test. -/
theorem W_four_bound (hq : 0 < q) (hq1 : q < 1) {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    fourW q ≤ W q c ∧ (W q c = fourW q → ∀ i, |c i| = 1) := by
  let B := p q 1 * p q (-1)
  let A := ∏ i, p q (c i)
  let D := ∏ i, p q (-c i)
  have hB : 0 < B := mul_pos (Theta.product_pos hq hq1 (by norm_num : (-1 : ℝ) ≤ 1))
    (Theta.product_pos hq hq1 le_rfl)
  have hw : 0 < W q c := add_pos
    (Finset.prod_pos fun i _ ↦ Theta.product_pos hq hq1 (abs_le.mp (hc i)).1)
    (Finset.prod_pos fun i _ ↦ Theta.product_pos hq hq1 (neg_le_neg (abs_le.mp (hc i)).2))
  have ham : 4 * (A * D) ≤ W q c ^ 2 := by
    change 4 * (A * D) ≤ (A + D) ^ 2
    nlinarith only [sq_nonneg (A - D)]
  have hle (i : I4) (_ : i ∈ Finset.univ) : B ≤ p q (c i) * p q (-c i) :=
    (pair_bound hq hq1 (hc i)).1
  have he : fourW q ^ 2 = 4 * B ^ 4 := by change (2 * B ^ 2) ^ 2 = _; ring
  have hconst : (∏ _i : I4, B) = B ^ 4 := by simp [I4]
  constructor
  · have h := Finset.prod_le_prod₀ (fun _ _ ↦ hB.le) hle
    rw [hconst, Finset.prod_mul_distrib] at h
    apply le_of_sq_le_sq _ hw.le
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans ham
  · intro h i
    by_contra hi
    have hlt := (hle i (Finset.mem_univ _)).lt_of_ne
      (fun e ↦ hi ((pair_bound hq hq1 (hc i)).2.mp e.symm))
    have hprod := Finset.prod_lt_prod₀ (fun _ _ ↦ hB) hle ⟨i, Finset.mem_univ _, hlt⟩
    rw [hconst, Finset.prod_mul_distrib] at hprod
    rw [h, he] at ham
    exact (not_lt_of_ge ham) (mul_lt_mul_of_pos_left hprod (by norm_num : (0 : ℝ) < 4))

theorem W_fourSign (q : ℝ) {k : I4} (hk : k ≠ 0) : W q (fourSign k) = fourW q := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals norm_num [W, fourSign, fourW, Fin.prod_univ_four]; ring

private lemma W_opposite (q : ℝ) (c : I4 → ℝ) : W q (-c) = W q c := by
  simp only [W, Pi.neg_apply, neg_neg, add_comm]

private lemma fourSign_of_first_pos (hq : 0 < q) (hq1 : q < 1) {c : I4 → ℝ}
    (hc : ∀ i, |c i| = 1) (h0 : c 0 = 1) (h : W q c = fourW q) :
    ∃ k : I4, k ≠ 0 ∧ c = fourSign k := by
  have hv : 0 < p q (-1) := Theta.product_pos hq hq1 le_rfl
  have hu : p q (-1) < p q 1 := Theta.product_lt_product hq hq1 le_rfl (by norm_num)
  have hsq : 0 < p q 1 ^ 2 - p q (-1) ^ 2 := by nlinarith
  have hall := sq_pos_of_pos hsq
  have hmix := mul_pos (mul_pos (hv.trans hu) hv) (sq_pos_of_pos (sub_pos.mpr hu))
  have hpm (i : I4) : c i = 1 ∨ c i = -1 := (abs_eq zero_le_one).mp (hc i)
  simp only [W, fourW, Fin.prod_univ_four, h0] at h
  rcases hpm 1 with h1 | h1 <;> rcases hpm 2 with h2 | h2 <;> rcases hpm 3 with h3 | h3
  all_goals simp only [h1, h2, h3, neg_neg] at h
  · linarith only [hall, h]
  · linarith only [hmix, h]
  · linarith only [hmix, h]
  · exact ⟨1, by decide, by funext i; fin_cases i <;> norm_num [fourSign, h0, h1, h2, h3]⟩
  · linarith only [hmix, h]
  · exact ⟨2, by decide, by funext i; fin_cases i <;> norm_num [fourSign, h0, h1, h2, h3]⟩
  · exact ⟨3, by decide, by funext i; fin_cases i <;> norm_num [fourSign, h0, h1, h2, h3]⟩
  · linarith only [hmix, h]

/-- Equality means two positive and two negative signs. Complementary pairs
have the same class, so the first sign is fixed up to global negation. -/
theorem W_eq_four_iff (hq : 0 < q) (hq1 : q < 1) {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    W q c = fourW q ↔ ∃ k : I4, k ≠ 0 ∧ (c = fourSign k ∨ c = -fourSign k) := by
  constructor
  · intro h
    have he := (W_four_bound hq hq1 hc).2 h
    rcases (abs_eq zero_le_one).mp (he 0) with h0 | h0
    · obtain ⟨k, hk, e⟩ := fourSign_of_first_pos hq hq1 he h0 h
      exact ⟨k, hk, .inl e⟩
    · obtain ⟨k, hk, e⟩ := fourSign_of_first_pos hq hq1 (c := -c)
        (by simp [he]) (by simp [h0]) (by rw [W_opposite, h])
      exact ⟨k, hk, .inr (by rw [← e, neg_neg])⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact W_fourSign q hk
    · rw [W_opposite, W_fourSign q hk]

/-! ## The subgroup and its translates in the chosen phase section -/

@[simp] theorem fourTranslate_zero (a : Point) : fourTranslate a 0 = a := by
  apply Subtype.ext
  funext i
  simp [fourTranslate, fourSign]

private lemma fourSign_mul {k l : I4} (h : k ≠ l) :
    ∃ j : I4, j ≠ 0 ∧ ∀ i, fourSign k i * fourSign l i = fourSign j i := by
  have htab : ∀ k l : Fin 4, k ≠ l → ∃ j : Fin 4, j ≠ 0 ∧ ∀ i : Fin 4,
      ((k = 0 ∨ i = 0 ∨ i = k) ↔ (l = 0 ∨ i = 0 ∨ i = l)) ↔
        (j = 0 ∨ i = 0 ∨ i = j) := by decide
  obtain ⟨j, hj, e⟩ := htab k l h
  refine ⟨j, hj, fun i ↦ ?_⟩
  unfold fourSign
  have he := e i
  split_ifs <;> norm_num <;> tauto

theorem fourTranslate_diff {k l : I4} (h : k ≠ l) (a : Point) :
    ∃ j : I4, j ≠ 0 ∧ fourTranslate a k = fourTranslate (fourTranslate a l) j := by
  obtain ⟨j, hj, e⟩ := fourSign_mul h
  refine ⟨j, hj, Subtype.ext ?_⟩
  funext i
  change (fourSign k i : ℂ) * a.val i =
    (fourSign j i : ℂ) * ((fourSign l i : ℂ) * a.val i)
  have hsq : fourSign l i * fourSign l i = 1 := by unfold fourSign; split <;> norm_num
  rw [← e, Complex.ofReal_mul, mul_assoc, ← mul_assoc (fourSign l i : ℂ),
    ← Complex.ofReal_mul, hsq, Complex.ofReal_one, one_mul]

theorem fourTranslate_ne_self (a : Point) {k : I4} (hk : k ≠ 0) : fourTranslate a k ≠ a := by
  obtain ⟨i, hi⟩ : ∃ i : I4, i ≠ 0 ∧ i ≠ k := by
    fin_cases k <;> decide
  intro he
  have h := congrArg (fun z : Point ↦ z.val i) he
  have hn : a.val i ≠ 0 := norm_ne_zero_iff.mp (by rw [a.property.1]; exact one_ne_zero)
  have he' : (fourSign k i : ℂ) * a.val i = 1 * a.val i := h.trans (one_mul _).symm
  have := mul_right_cancel₀ hn he'
  norm_num [fourSign, hk, hi.1, hi.2] at this

theorem fourTranslate_injective (a : Point) : Function.Injective (fourTranslate a) := by
  intro k l e
  by_contra h
  obtain ⟨j, hj, he⟩ := fourTranslate_diff h a
  exact fourTranslate_ne_self _ hj (he.symm.trans e)

theorem C_fourTranslate (a : Point) (k i : I4) :
    C a i (fourTranslate a k) = fourSign k i := by
  change ((fourSign k i : ℂ) * a.val i * conj (a.val i)).re = _
  rw [mul_assoc, show a.val i * conj (a.val i) = 1 from rel_self a i, mul_one,
    Complex.ofReal_re]

private lemma phase_of_abs_cos {a x : Point} {i : I4} (h : |C a i x| = 1) :
    x.val i = (C a i x : ℂ) * a.val i := by
  have hsq : C a i x ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
  have hs : S a i x = 0 := by nlinarith [unit_eq a x i]
  have he : rel a x i = (C a i x : ℂ) := Complex.ext rfl hs
  rw [← he, rel, mul_assoc, mul_comm (conj (a.val i)),
    show a.val i * conj (a.val i) = 1 from rel_self a i, mul_one]

/-- The minimum of a single summand in the ordered energy. -/
def fourPairMin (b : ℝ) : ℝ :=
  Theta.gaussianFactor b ^ 4 * fourW (Real.exp (-π ^ 2 / b))

theorem fourPairMin_le_V (hb : 0 < b) (x y : Point) : fourPairMin b ≤ V b x y := by
  rw [V_normalization hb, fourPairMin]
  exact mul_le_mul_of_nonneg_left
    (W_four_bound (Real.exp_pos _) (Theta.nome_lt_one hb) (C_bound y x)).1 (by positivity)

/-- A minimizing difference is exactly a nonzero element of the four-point subgroup. -/
theorem V_eq_fourPairMin_iff (hb : 0 < b) (x y : Point) :
    V b x y = fourPairMin b ↔ ∃ k : I4, k ≠ 0 ∧ x = fourTranslate y k := by
  rw [V_normalization hb, fourPairMin, mul_right_inj' (pow_pos (Theta.gaussianFactor_pos hb) 4).ne']
  constructor
  · intro h
    have hpm := (W_four_bound (Real.exp_pos _) (Theta.nome_lt_one hb) (C_bound y x)).2 h
    have he (i : I4) := phase_of_abs_cos (a := y) (x := x) (i := i) (hpm i)
    obtain ⟨k, hk, e | e⟩ := (W_eq_four_iff (Real.exp_pos _) (Theta.nome_lt_one hb)
      (C_bound y x)).mp h
    · refine ⟨k, hk, Subtype.ext ?_⟩
      funext i
      exact (he i).trans (by rw [show C y i x = fourSign k i from congrFun e i]; rfl)
    · exfalso
      apply no_opposite (fourTranslate y k) x
      funext i
      rw [he i, show C y i x = -fourSign k i from congrFun e i, Complex.ofReal_neg, neg_mul]
      rfl
  · rintro ⟨k, hk, rfl⟩
    simp_rw [C_fourTranslate]
    exact W_fourSign _ hk

/-! ## Lists of four occurrences -/

/-- A four-element list with all differences nontrivial subgroup elements
contains each element of one coset exactly once. -/
theorem isFourTranslate_iff_pairwise (x : I4 → Point) :
    IsFourTranslate x ↔ ∀ i j, i ≠ j → ∃ k : I4, k ≠ 0 ∧ x i = fourTranslate (x j) k := by
  constructor
  · rintro ⟨a, σ, h⟩ i j hij
    rw [h i, h j]
    exact fourTranslate_diff (σ.injective.ne hij) a
  · intro h
    have hinj : Function.Injective x := by
      intro i j e
      by_contra hij
      obtain ⟨k, hk, he⟩ := h i j hij
      exact fourTranslate_ne_self (x j) hk (he.symm.trans e)
    have hex (i : I4) : ∃ k, x i = fourTranslate (x 0) k := by
      by_cases hi : i = 0
      · exact ⟨0, by rw [hi, fourTranslate_zero]⟩
      · obtain ⟨k, _, he⟩ := h i 0 hi
        exact ⟨k, he⟩
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro i j e
      apply hinj
      rw [hf i, hf j, e]
    exact ⟨x 0, Equiv.ofBijective f hfinj.bijective_of_finite, hf⟩

private lemma twelve_pairs (a : ℝ) :
    (∑ i : I4, ∑ _j ∈ Finset.univ.erase i, a) = 12 * a := by
  simp [Finset.card_erase_of_mem, I4]
  ring

/-- Sharp numerical lower bound, with equality tested on each ordered pair. -/
theorem four_energy_bound (hb : 0 < b) (x : I4 → Point) :
    12 * fourPairMin b ≤ ordered 4 b x ∧
      (ordered 4 b x = 12 * fourPairMin b ↔ IsFourTranslate x) := by
  have hle (i j : I4) (_ : j ∈ Finset.univ.erase i) :
      fourPairMin b ≤ V b (x i) (x j) := fourPairMin_le_V hb _ _
  have hs (i : I4) (_ : i ∈ Finset.univ) :
      (∑ _j ∈ Finset.univ.erase i, fourPairMin b) ≤
      ∑ j ∈ Finset.univ.erase i, V b (x i) (x j) := Finset.sum_le_sum (hle i)
  rw [← twelve_pairs, ordered, isFourTranslate_iff_pairwise]
  refine ⟨Finset.sum_le_sum hs, ?_⟩
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hs]
  constructor
  · intro h i j hij
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    have he := (Finset.sum_eq_sum_iff_of_le (hle i)).mp (h i (Finset.mem_univ _)) j hj
    exact (V_eq_fourPairMin_iff hb _ _).mp he.symm
  · intro h i _
    refine (Finset.sum_eq_sum_iff_of_le (hle i)).mpr fun j hj ↦ ?_
    exact ((V_eq_fourPairMin_iff hb _ _).mpr (h i j (Finset.mem_erase.mp hj).1.symm)).symm

/-- All translates attain the lower bound, independently of the parameter. -/
theorem ordered_fourTranslate (hb : 0 < b) (a : Point) :
    ordered 4 b (fourTranslate a) = 12 * fourPairMin b :=
  (four_energy_bound hb _).2.mpr ⟨a, Equiv.refl I4, fun _ ↦ rfl⟩

/-- The four-point clause of Theorem 1, allowing arbitrary lists with repetitions. -/
theorem four_point_minimum_iff (hb : 0 < b) (x : I4 → Point) :
    (∀ y : I4 → Point, ordered 4 b x ≤ ordered 4 b y) ↔ IsFourTranslate x := by
  constructor
  · intro h
    apply (four_energy_bound hb x).2.mp
    exact le_antisymm ((h (fourTranslate origin)).trans_eq (ordered_fourTranslate hb origin))
      (four_energy_bound hb x).1
  · intro h y
    rw [(four_energy_bound hb x).2.mpr h]
    exact (four_energy_bound hb y).1

/-- A single four-point list minimizes the ordered energy for every positive b. -/
theorem exists_four_point_minimum :
    ∃ x : I4 → Point, IsFourTranslate x ∧
      ∀ b : ℝ, 0 < b → ∀ y : I4 → Point, ordered 4 b x ≤ ordered 4 b y := by
  have h : IsFourTranslate (fourTranslate origin) := ⟨origin, Equiv.refl _, fun _ ↦ rfl⟩
  exact ⟨fourTranslate origin, h, fun _ hb ↦ (four_point_minimum_iff hb _).mpr h⟩

end Torus

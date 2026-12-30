-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Quadrature

/-!
# The nine-point equality configurations in Theorem 1

After translating one member to zero, the test detects ternary words agreeing
in exactly one coordinate. The first two coordinates therefore index the
points injectively. For a full grid the two rows over (1,0) and (0,1) fix
all the signs, and comparing with these rows and zero forces every other row.
-/

@[expose] public section
noncomputable section
namespace Torus.Clique

open Weights ComplexConjugate

/-- The four possible positions of the single common coordinate. -/
def OneMatch (u w : Word) : Prop :=
  (u 0 = w 0 ∧ u 1 ≠ w 1 ∧ u 2 ≠ w 2 ∧ u 3 ≠ w 3) ∨
  (u 0 ≠ w 0 ∧ u 1 = w 1 ∧ u 2 ≠ w 2 ∧ u 3 ≠ w 3) ∨
  (u 0 ≠ w 0 ∧ u 1 ≠ w 1 ∧ u 2 = w 2 ∧ u 3 ≠ w 3) ∨
  (u 0 ≠ w 0 ∧ u 1 ≠ w 1 ∧ u 2 ≠ w 2 ∧ u 3 = w 3)

instance (u w : Word) : Decidable (OneMatch u w) := by
  unfold OneMatch
  infer_instance

private theorem root_pair (s t : ZMod 3) :
    root t * conj (root s) = root (t - s) := by
  have cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
  have h : (-1 : ZMod 3) ≠ 1 := by decide
  have h₁ : (1 : ZMod 3) - -1 = -1 := by decide
  have h₂ : (-1 : ZMod 3) - 1 = 1 := by decide
  rcases cases s with rfl | rfl | rfl <;> rcases cases t with rfl | rfl | rfl <;>
    simp only [sub_zero, zero_sub, sub_self, neg_neg, h₁, h₂] <;>
    apply Complex.ext <;> norm_num [root, h] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem projected (a : Point) (u : Word) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ i, (ternary a u).val i = e * (a.val i * root (u i)) := by
  unfold ternary
  generalize_proofs h
  rcases project_cases _ h with hp | hp
  · exact ⟨1, by norm_num, by simp [hp]⟩
  · exact ⟨-1, by norm_num, by simp [hp]⟩

private theorem relative (a : Point) (u w : Word) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ i, rel (ternary a u) (ternary a w) i =
      e * root (w i - u i) := by
  obtain ⟨b, hb, hu⟩ := projected a u
  obtain ⟨c, hc, hw⟩ := projected a w
  refine ⟨c * b, by rw [mul_pow, hc, hb, mul_one], fun i => ?_⟩
  have he : rel (ternary a u) (ternary a w) i =
      ((c * b : ℝ) : ℂ) * (root (w i) * conj (root (u i))) := by
    rw [rel, hu, hw, map_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    calc
      _ = c * b * (root (w i) * conj (root (u i))) * rel a a i := by
        unfold rel
        ac_rfl
      _ = _ := by rw [rel_self, mul_one]
  rw [he, root_pair]

/-- The possible sign change in the section representative cancels in the test. -/
theorem test_ternary_iff (a : Point) (u w : Word) :
    test (ternary a u) (ternary a w) = 0 ↔ OneMatch u w := by
  obtain ⟨e, he, hr⟩ := relative a u w
  have hc (i) : C (ternary a u) i (ternary a w) =
      e * (if u i = w i then 1 else -1 / 2) := by
    rw [C, hr, Complex.re_ofReal_mul]
    by_cases heq : u i = w i
    · simp [heq]
    · simp [root, sub_eq_zero, heq, Ne.symm heq]
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm)
  simp only [test, hc, OneMatch]
  split_ifs <;> rcases hs with rfl | rfl <;> norm_num [*]

private def Compatible (u w : Word) : Prop := u = w ∨ OneMatch u w

private instance (u w : Word) : Decidable (Compatible u w) := by
  unfold Compatible
  infer_instance

private theorem word_eta (u : Word) : u = ![u 0, u 1, u 2, u 3] := by
  funext i
  fin_cases i <;> rfl

/-- The two axis rows have four nonzero entries in the last two columns,
and exactly one of the two columns agrees. This leaves eight sign choices. -/
private theorem axis_rows : ∀ p q r s : ZMod 3,
    Compatible ![1, 0, p, q] 0 → Compatible ![0, 1, r, s] 0 →
    Compatible ![1, 0, p, q] ![0, 1, r, s] →
    ∃ v : Variant, SignedC v ![1, 0, p, q] ∧ SignedC v ![0, 1, r, s] := by
  decide +kernel

/-- Check the 81 possible words against the three prescribed rows.
Equality is allowed so this check also covers the prescribed rows themselves. -/
private theorem forced_row : ∀ (v : Variant) (s t p q : ZMod 3),
    Compatible ![s, t, p, q] 0 →
    Compatible ![s, t, p, q] (codeword v 1 0) →
    Compatible ![s, t, p, q] (codeword v 0 (ternarySign v.1)) →
    SignedC v ![s, t, p, q] := by
  decide +kernel

private theorem code_match : ∀ (v : Variant) (i j : ZMod 3 × ZMod 3), i ≠ j →
    OneMatch (codeword v i.1 i.2) (codeword v j.1 j.2) := by
  decide +kernel

/-- Every two distinct parameter pairs give a test zero, in every translate. -/
theorem test_codeword (a : Point) (v : Variant) (i j : ZMod 3 × ZMod 3) (h : i ≠ j) :
    test (ternary a (codeword v i.1 i.2)) (ternary a (codeword v j.1 j.2)) = 0 :=
  (test_ternary_iff _ _ _).mpr (code_match v i j h)

theorem code_injective (a : Point) (v : Variant) :
    Function.Injective (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2)) := by
  intro i j hij
  by_contra h
  have e := test_codeword a v i j h
  change ternary a (codeword v i.1 i.2) = ternary a (codeword v j.1 j.2) at hij
  rw [hij, test_self] at e
  norm_num at e

theorem code_pairwise (a : Point) (v : Variant) :
    (Set.range (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2))).Pairwise
      (fun x y => test x y = 0) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  exact test_codeword a v i j (fun e => h (by rw [e]))

theorem code_ncard (a : Point) (v : Variant) :
    (Set.range (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2))).ncard = 9 := by
  rw [Set.ncard_range_of_injective (code_injective a v), Nat.card_eq_fintype_card]
  norm_num [ZMod.card]

/-- Translate any indexed family to ternary words. The first two coordinates
give an injection even before imposing any cardinality assumption. -/
private theorem lift {ι : Type} (x : ι → Point) (hx : Function.Injective x)
    (h : ∀ i j, i ≠ j → test (x i) (x j) = 0) (o : ι) :
    ∃ w : ι → Word, w o = 0 ∧ (∀ i, ternary (x o) (w i) = x i) ∧
      Function.Injective (fun i => (w i 0, w i 1)) ∧ ∀ i j, Compatible (w i) (w j) := by
  have rep (i : ι) : ∃ u : Word, (i = o → u = 0) ∧ ternary (x o) u = x i := by
    by_cases he : i = o
    · subst i
      exact ⟨0, fun _ => rfl, ternary_zero _⟩
    obtain ⟨l, hl⟩ := test_zero _ _ (h o i (Ne.symm he))
    exact ⟨labelWord l, fun e => (he e).elim, hl⟩
  choose w hw using rep
  have hm (i j : ι) (hne : i ≠ j) : OneMatch (w i) (w j) := by
    apply (test_ternary_iff (x o) _ _).mp
    rw [(hw i).2, (hw j).2]
    exact h i j hne
  refine ⟨w, (hw o).1 rfl, fun i => (hw i).2, ?_, ?_⟩
  · intro i j hij
    have ⟨h₀, h₁⟩ := Prod.mk.inj hij
    by_contra hne
    rcases hm i j hne with h' | h' | h' | h'
    · exact h'.2.1 h₁
    · exact h'.1 h₀
    · exact h'.1 h₀
    · exact h'.1 h₀
  · intro i j
    by_cases e : x i = x j
    · exact Or.inl (congrArg w (hx e))
    · exact Or.inr (hm i j (fun hij => e (congrArg x hij)))

private theorem grid_card : Fintype.card (ZMod 3 × ZMod 3) = 9 := by
  norm_num [ZMod.card]

/-- A set satisfying the off-diagonal pair condition fits into nine slots.
For a nonempty set the slots can all be filled by members of the set. -/
theorem exists_cover (support : Set Point)
    (h : support.Pairwise (fun x y => test x y = 0)) :
    ∃ x : Fin 9 → Point, support ⊆ Set.range x := by
  rcases support.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact ⟨fun _ => origin, he ▸ Set.empty_subset _⟩
  let o : support := ⟨a, ha⟩
  let : Nonempty support := ⟨o⟩
  obtain ⟨w, _, _, hi, _⟩ := lift (fun i : support => i.val) Subtype.val_injective
    (fun i j hij => h i.property j.property (fun e => hij (Subtype.ext e))) o
  let e := Fintype.equivFinOfCardEq grid_card
  let f : support → Fin 9 := fun i => e (w i 0, w i 1)
  have hf : Function.Injective f := e.injective.comp hi
  refine ⟨fun k => (Function.invFun f k).val, ?_⟩
  intro b hb
  exact ⟨f ⟨b, hb⟩, congrArg Subtype.val (Function.leftInverse_invFun hf ⟨b, hb⟩)⟩

theorem finite_ncard_le (support : Set Point)
    (h : support.Pairwise (fun x y => test x y = 0)) :
    support.Finite ∧ support.ncard ≤ 9 := by
  classical
  obtain ⟨x, hx⟩ := exists_cover support h
  refine ⟨(Set.finite_range x).subset hx, (Set.ncard_le_ncard hx).trans ?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  simpa using Fintype.card_range_le x

/-- Identify the variant from the two axis rows of a full grid. -/
private theorem signed_grid (w : Fin 9 → Word) (h0 : w 0 = 0)
    (hs : Function.Surjective (fun i => (w i 0, w i 1)))
    (hc : ∀ i j, Compatible (w i) (w j)) :
    ∃ v : Variant, ∀ k, SignedC v (w k) := by
  have hz (k) : Compatible (w k) 0 := h0 ▸ hc k 0
  obtain ⟨i, hi⟩ := hs (1, 0)
  obtain ⟨j, hj⟩ := hs (0, 1)
  have ⟨hi₀, hi₁⟩ := Prod.mk.inj hi
  have ⟨hj₀, hj₁⟩ := Prod.mk.inj hj
  have ei := word_eta (w i)
  have ej := word_eta (w j)
  rw [hi₀, hi₁] at ei
  rw [hj₀, hj₁] at ej
  have ha := axis_rows (w i 2) (w i 3) (w j 2) (w j 3)
  rw [← ei, ← ej] at ha
  obtain ⟨v, hvi, hvj⟩ := ha (hz i) (hz j) (hc i j)
  have ai : w i = codeword v 1 0 :=
    (eq_codeword_iff _ _ _ _).mpr ⟨hvi, hi₀, by rw [hi₁, mul_zero]⟩
  have aj : w j = codeword v 0 (ternarySign v.1) :=
    (eq_codeword_iff _ _ _ _).mpr ⟨hvj, hj₀, by rw [hj₁, mul_one]⟩
  refine ⟨v, fun k => ?_⟩
  have hf := forced_row v (w k 0) (w k 1) (w k 2) (w k 3)
  rw [← word_eta, ← ai, ← aj] at hf
  exact hf (hz k) (hc k i) (hc k j)

/-- The translation can be chosen to be the first point of the given list. -/
theorem classify_at_first (x : Fin 9 → Point) (hx : Function.Injective x)
    (h : ∀ i j, i ≠ j → test (x i) (x j) = 0) :
    ∃ v : Variant, Set.range x = Set.range
      (fun st : ZMod 3 × ZMod 3 => ternary (x 0) (codeword v st.1 st.2)) := by
  obtain ⟨w, h0, hw, hi, hc⟩ := lift x hx h 0
  have hs : Function.Surjective (fun i => (w i 0, w i 1)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hi, (Fintype.card_fin 9).trans grid_card.symm⟩).2
  obtain ⟨v, hv⟩ := signed_grid w h0 hs hc
  refine ⟨v, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨s, t, he⟩ := (signedC_iff _ _).mp (hv i)
    exact ⟨(s, t), (congrArg (ternary (x 0)) he.symm).trans (hw i)⟩
  · rintro _ ⟨⟨s, t⟩, rfl⟩
    obtain ⟨i, hi'⟩ := hs (s, ternarySign v.1 * t)
    have ⟨hi₀, hi₁⟩ := Prod.mk.inj hi'
    have he : w i = codeword v s t := by
      refine (eq_codeword_iff _ _ _ _).mpr ⟨hv i, hi₀, ?_⟩
      rw [hi₁]
      unfold ternarySign
      split <;> simp
    exact ⟨i, (hw i).symm.trans (congrArg (ternary (x 0)) he)⟩

theorem classify (x : Fin 9 → Point) (hx : Function.Injective x)
    (h : ∀ i j, i ≠ j → test (x i) (x j) = 0) :
    ∃ (a : Point) (v : Variant), Set.range x = Set.range
      (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2)) :=
  ⟨x 0, classify_at_first x hx h⟩

/-- The finite equality classification in Theorem 1, in both directions. -/
theorem classify_iff (support : Set Point) :
    support.Pairwise (fun x y => test x y = 0) ∧ support.ncard = 9 ↔
    ∃ (a : Point) (v : Variant), support = Set.range
      (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2)) := by
  constructor
  · rintro ⟨h, hcard⟩
    let : Fintype support := (finite_ncard_le support h).1.fintype
    let e : Fin 9 ≃ support :=
      (Fintype.equivFinOfCardEq (α := support) (by rw [Set.fintypeCard_eq_ncard, hcard])).symm
    let x : Fin 9 → Point := fun i => (e i).val
    have hx : Function.Injective x := Subtype.val_injective.comp e.injective
    have hr : support = Set.range x := by
      refine Set.Subset.antisymm ?_ ?_
      · intro b hb
        exact ⟨e.symm ⟨b, hb⟩, congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩
      · rintro _ ⟨i, rfl⟩
        exact (e i).property
    rw [hr]
    exact classify x hx fun i j hij =>
      h (e i).property (e j).property (fun he => hij (hx he))
  · rintro ⟨a, v, rfl⟩
    exact ⟨code_pairwise a v, code_ncard a v⟩

/-- The relative word between any two members is independent of the base.
The two signs must agree because no cube root is the negative of another. -/
private theorem relative_word {a : Point} {u w z : Word}
    (h : ternary (ternary a u) z = ternary a w) : z = w - u := by
  obtain ⟨e, he, hs⟩ := relative a u w
  obtain ⟨f, hf, ht⟩ := relative (ternary a u) 0 z
  rw [ternary_zero, h] at ht
  have hn : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    intro h0
    norm_num [h0] at hf)
  funext i
  have hi := (ht i).symm.trans (hs i)
  rw [Pi.zero_apply, sub_zero] at hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hf.symm) with hp | hp
  · rw [hp] at hi
    exact root_injective (mul_left_cancel₀ hn hi)
  · rw [hp, Complex.ofReal_neg, neg_mul, ← mul_neg] at hi
    have hr := congrArg Complex.re (mul_left_cancel₀ hn hi)
    unfold root at hr
    split_ifs at hr <;> norm_num at hr

private theorem signed_sub (v : Variant) {u w : Word}
    (hu : SignedC v u) (hw : SignedC v w) : SignedC v (w - u) := by
  simp only [SignedC, Pi.sub_apply, hw.1, hw.2, hu.1, hu.2]
  constructor <;> ring

/-- Allowing the translation to vary still leaves a unique signed subgroup. -/
theorem variant_unique {a b : Point} {v v' : Variant}
    (h : Set.range (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2)) =
         Set.range (fun st : ZMod 3 × ZMod 3 => ternary b (codeword v' st.1 st.2))) :
    v = v' := by
  have h0 : codeword v 0 0 = 0 := by
    symm
    rw [eq_codeword_iff]
    simp [SignedC]
  have mem (s t : ZMod 3) : ∃ i : ZMod 3 × ZMod 3,
      ternary b (codeword v' i.1 i.2) = ternary a (codeword v s t) := by
    change ternary a (codeword v s t) ∈ Set.range
      (fun st : ZMod 3 × ZMod 3 => ternary b (codeword v' st.1 st.2))
    rw [← h]
    exact ⟨(s, t), rfl⟩
  obtain ⟨i, hi⟩ := mem 0 0
  rw [h0, ternary_zero] at hi
  have incl (s t) : SignedC v' (codeword v s t) := by
    obtain ⟨j, hj⟩ := mem s t
    rw [← hi] at hj
    rw [relative_word hj.symm]
    exact signed_sub v' ((signedC_iff _ _).mpr ⟨_, _, rfl⟩) ((signedC_iff _ _).mpr ⟨_, _, rfl⟩)
  have axes : ∀ v w : Variant,
      SignedC w (codeword v 1 0) → SignedC w (codeword v 0 1) → v = w := by decide
  exact axes v v' (incl 1 0) (incl 0 1)

theorem classify_unique (support : Set Point)
    (h : support.Pairwise (fun x y => test x y = 0)) (hc : support.ncard = 9) :
    ∃! v : Variant, ∃ a : Point, support = Set.range
      (fun st : ZMod 3 × ZMod 3 => ternary a (codeword v st.1 st.2)) := by
  obtain ⟨a, v, hv⟩ := (classify_iff support).mp ⟨h, hc⟩
  refine ⟨v, ⟨a, hv⟩, ?_⟩
  rintro v' ⟨b, hv'⟩
  exact variant_unique (hv'.symm.trans hv)

end Torus.Clique

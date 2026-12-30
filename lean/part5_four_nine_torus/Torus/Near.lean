-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Nine
public import Torus.NearDefs

/-!
# Rounding approximate cliques on the checkerboard torus

Use the first point as origin and round every point to a ternary translate. Distinct
words have chord distance at least one, even after changing the common sign. Thus
three errors of size at most 1/10 preserve the exact label on every edge. Uniqueness
of rounding also preserves every smaller error bound from the first point.
-/
@[expose] public section
noncomputable section
namespace Torus.Near

private theorem root_gap (u v : ZMod 3) (hne : u ≠ v) :
    1 ≤ ‖root u - root v‖ ∧ 1 ≤ ‖root u + root v‖ := by
  have hr : (root (v - u)).re = -1 / 2 := by simp [root, sub_ne_zero.mpr hne.symm]
  have hv : root u * root (v - u) = root v := by
    rw [← Witness.root_add, add_comm, sub_add_cancel]
  have hsub : root u - root v = root u * (1 - root (v - u)) := by
    rw [mul_sub, mul_one, hv]
  have hadd : root u + root v = root u * (1 + root (v - u)) := by
    rw [mul_add, mul_one, hv]
  rw [hsub, hadd, norm_mul, norm_mul, root_norm, one_mul, one_mul]
  constructor
  · have h := Complex.re_le_norm (1 - root (v - u))
    rw [Complex.sub_re, Complex.one_re, hr] at h
    linarith
  · have h := Complex.sq_norm_sub_sq_re (1 + root (v - u))
    have k := Complex.sq_norm_sub_sq_re (root (v - u))
    rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add, hr] at h
    rw [root_norm, hr] at k
    nlinarith [norm_nonneg (1 + root (v - u))]

/-- A single differing coordinate separates both possible choices of sign. -/
theorem ternary_separation (a : Point) {u w : Word} (hne : u ≠ w) :
    1 ≤ chord (ternary a u) (ternary a w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hg := root_gap (u i) (w i) hi
  unfold ternary
  rw [chord_project_project]
  refine le_min (le_trans ?_ (norm_le_pi_norm _ i)) (le_trans ?_ (norm_le_pi_norm _ i))
  · simp only [Pi.sub_apply, ← mul_sub, norm_mul, a.property.1, one_mul]
    exact hg.1
  · simp only [Pi.add_apply, ← mul_add, norm_mul, a.property.1, one_mul]
    exact hg.2

theorem one_le_chord_add_of_near {r : ℝ} {x y : Point} (h : near r x y) :
    1 ≤ chord x y + r := by
  obtain ⟨l, hl⟩ := h
  have hne : (0 : Word) ≠ labelWord l := by
    intro he
    exact node_ne y l ((congrArg (ternary y) he.symm).trans (ternary_zero y))
  have hs := ternary_separation y hne
  rw [ternary_zero] at hs
  exact hs.trans ((chord_triangle y x (node y l)).trans (add_le_add (chord_comm y x).le hl))

/-- A common shift of the phases preserves chord distance. -/
theorem chord_ternary (x y : Point) (u : Word) :
    chord (ternary x u) (ternary y u) = chord x y := by
  have heq (z w : Phases) (h : ∀ i, ‖z i‖ = ‖w i‖) : ‖z‖ = ‖w‖ := by
    apply le_antisymm <;> rw [pi_norm_le_iff_of_nonempty] <;> intro i
    · exact (h i).le.trans (norm_le_pi_norm w i)
    · exact (h i).ge.trans (norm_le_pi_norm z i)
  unfold ternary
  rw [chord_project_project, chord]
  refine congrArg₂ min (heq _ _ fun i => ?_) (heq _ _ fun i => ?_)
  · simp [← sub_mul]
  · simp [← add_mul]

private theorem chord_ternary_add (x a : Point) (u w : Word) :
    chord x (ternary (ternary a u) w) = chord x (ternary a (u + w)) := by
  let z : Phases := fun i => a.val i * root ((u + w) i)
  have hp : (ternary a u).val = (fun i => a.val i * root (u i)) ∨
      (ternary a u).val = -(fun i => a.val i * root (u i)) := by
    unfold ternary
    exact project_cases _ _
  have hz : (fun i => (ternary a u).val i * root (w i)) = z ∨
      (fun i => (ternary a u).val i * root (w i)) = -z := by
    rcases hp with h | h
    · left
      funext i
      simp [z, h, Witness.root_add, mul_assoc]
    · right
      funext i
      simp [z, h, Witness.root_add, mul_assoc]
  conv_lhs => rw [ternary, chord_project_right]
  conv_rhs => rw [ternary, chord_project_right]
  rcases hz with h | h
  · rw [h]
  · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

/-- Two roundings of the same point coincide if their error bounds sum to less than one. -/
theorem unique_rounding {x a : Point} {u w : Word} {r s : ℝ}
    (hu : chord x (ternary a u) ≤ r) (hw : chord x (ternary a w) ≤ s)
    (hrs : r + s < 1) : u = w := by
  by_contra hne
  have h := chord_triangle (ternary a u) x (ternary a w)
  rw [chord_comm (ternary a u) x] at h
  exact hrs.not_ge ((ternary_separation a hne).trans (h.trans (add_le_add hu hw)))

/-- The rounded edge has the label supplied by the approximate edge. -/
theorem round_pair {x y a : Point} {u w : Word} {r : ℝ} (hr : 3 * r < 1)
    (hx : chord x (ternary a u) ≤ r) (hy : chord y (ternary a w) ≤ r)
    (h : near r x y) : test (ternary a u) (ternary a w) = 0 := by
  obtain ⟨l, hl⟩ := h
  have hshift : chord x (ternary a (w + labelWord l)) ≤ r + r := by
    rw [← chord_ternary_add]
    refine (chord_triangle x (ternary y (labelWord l)) _).trans (add_le_add hl ?_)
    rw [chord_ternary]
    exact hy
  have he := unique_rounding hx hshift (by linarith)
  rw [he, Clique.test_ternary_iff]
  have hlabel : ∀ m : Label, Clique.OneMatch (labelWord m) 0 := by decide
  simpa [Clique.OneMatch] using hlabel l

/-- Round an indexed family around `x o`. The same choice works at all smaller scales. -/
theorem round_family {ι : Type*} (x : ι → Point) (o : ι) {r : ℝ}
    (hr : 0 ≤ r) (hsmall : 3 * r < 1) (h : ∀ i j, i ≠ j → near r (x i) (x j)) :
    ∃ y : ι → Point, y o = x o ∧ Function.Injective y ∧
      (∀ i j, i ≠ j → test (y i) (y j) = 0) ∧
      ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ r → (i = o ∨ near t (x i) (x o)) → chord (x i) (y i) ≤ t := by
  have approx (i : ι) (t : ℝ) (ht : 0 ≤ t) (hi : i = o ∨ near t (x i) (x o)) :
      ∃ u : Word, chord (x i) (ternary (x o) u) ≤ t := by
    rcases hi with rfl | ⟨l, hl⟩
    · exact ⟨0, by simpa using ht⟩
    · exact ⟨labelWord l, hl⟩
  choose w hw using fun i => approx i r hr (or_iff_not_imp_left.mpr (h i o))
  let y (i : ι) := ternary (x o) (w i)
  have hp (i j : ι) (hne : i ≠ j) : test (y i) (y j) = 0 :=
    round_pair hsmall (hw i) (hw j) (h i j hne)
  refine ⟨y, ?_, ?_, hp, ?_⟩
  · have ho : w o = 0 := unique_rounding (s := 0) (hw o) (by simp) (by linarith)
    exact (congrArg (ternary (x o)) ho).trans (ternary_zero _)
  · intro i j hij
    by_contra hne
    have he := hp i j hne
    rw [hij, test_self] at he
    norm_num at he
  · intro i t ht htr hi
    obtain ⟨u, hu⟩ := approx i t ht hi
    have he := unique_rounding (hw i) hu (by linarith)
    unfold y
    rw [he]
    exact hu

theorem no_ten (x : Fin 10 → Point)
    (h : ∀ i j, i ≠ j → near (1 / 10) (x i) (x j)) : False := by
  obtain ⟨y, _, hy, hp, _⟩ := round_family x 0 (by norm_num) (by norm_num) h
  have hpair : (Set.range y).Pairwise (fun a b => test a b = 0) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hp i j (fun e => hne (congrArg y e))
  have hcard := (Clique.finite_ncard_le _ hpair).2
  rw [Set.ncard_range_of_injective hy, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  norm_num at hcard

/-- The translation can be taken to be exactly the first point. -/
theorem match_nine_at_first (x : Fin 9 → Point) {r : ℝ}
    (hr : 0 ≤ r) (hsmall : 3 * r < 1) (h : ∀ i j, i ≠ j → near r (x i) (x j)) :
    ∃ v : Weights.Variant, ∃ e : Fin 9 ≃ Grid,
      ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ r → (i = 0 ∨ near t (x i) (x 0)) →
        chord (x i) (code (x 0) v (e i)) ≤ t := by
  obtain ⟨y, h0, hy, hp, ht⟩ := round_family x 0 hr hsmall h
  obtain ⟨v, hv⟩ := Clique.classify_at_first y hy hp
  rw [h0] at hv
  change Set.range y = Set.range (code (x 0) v) at hv
  have mem (i : Fin 9) : ∃ p : Grid, code (x 0) v p = y i := by
    change y i ∈ Set.range (code (x 0) v)
    rw [← hv]
    exact Set.mem_range_self i
  choose f hf using mem
  have hi : Function.Injective f := by
    intro i j e
    apply hy
    rw [← hf i, ← hf j, e]
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, by norm_num [Grid, ZMod.card]⟩
  refine ⟨v, Equiv.ofBijective f hb, fun i t ht₀ htr hi => ?_⟩
  change chord (x i) (code (x 0) v (f i)) ≤ t
  rw [hf i]
  exact ht i t ht₀ htr hi

theorem match_nine (x : Fin 9 → Point)
    (h : ∀ i j, i ≠ j → near (1 / 10) (x i) (x j)) :
    ∃ a : Point, ∃ v : Weights.Variant, ∃ e : Fin 9 ≃ Grid,
      ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 10 → (i = 0 ∨ near t (x i) (x 0)) →
        chord (x i) (code a v (e i)) ≤ t :=
  ⟨x 0, match_nine_at_first x (by norm_num) (by norm_num) h⟩

/-- A common positive radius for the ten-point obstruction and nine-point matching. -/
theorem exists_radius :
    ∃ r : ℝ, 0 < r ∧
      (∀ x : Fin 10 → Point, (∀ i j, i ≠ j → near r (x i) (x j)) → False) ∧
      (∀ x : Fin 9 → Point, (∀ i j, i ≠ j → near r (x i) (x j)) →
        ∃ a : Point, ∃ v : Weights.Variant, ∃ e : Fin 9 ≃ Grid,
          ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ r → (i = 0 ∨ near t (x i) (x 0)) →
            chord (x i) (code a v (e i)) ≤ t) :=
  ⟨1 / 10, by norm_num, no_ten, match_nine⟩

end Torus.Near

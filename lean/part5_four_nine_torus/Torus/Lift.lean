-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements

public import Torus.Definitions
public import Torus.Polynomial
public import Torus.Weights

/-!
# Lifting the zeros of the polynomial to ternary phases (§V.1)

Projection can change the phases by a common minus sign. The three cube roots
of unity are disjoint from their negatives, so the ternary label is unique.
-/

@[expose] public section

noncomputable section
namespace Torus

/-- The exceptional coordinate followed by the three sign bits in coordinate order. -/
abbrev Label := Fin 4 × Fin 2 × Fin 2 × Fin 2

@[simp] theorem root_zero : root 0 = 1 := rfl

theorem root_injective : Function.Injective root := by
  have cases : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = -1 := by decide
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  have hs : 0 < Real.sqrt 3 := by positivity
  intro u v h
  rcases cases u with rfl | rfl | rfl <;> rcases cases v with rfl | rfl | rfl <;>
    first | rfl | norm_num [root, hne, Complex.ext_iff] at h
  all_goals linarith only [hs, h]

private theorem root_ne_neg (u v : ZMod 3) : root u ≠ -root v := by
  intro h
  have hr := congrArg Complex.re h
  unfold root at hr
  split_ifs at hr <;> norm_num at hr

/-- Translate a ternary vector by the base point and return to the chosen section. -/
def node (a : Point) (l : Label) : Point :=
  project (fun i => a.val i * root (Weights.point l.1 l.2.1 l.2.2.1 l.2.2.2 i))
    (fun i => by simp [a.property.1])

theorem node_rel (a : Point) (l : Label) :
    (fun i => rel a (node a l) i) =
      (fun i => root (Weights.point l.1 l.2.1 l.2.2.1 l.2.2.2 i)) ∨
    (fun i => rel a (node a l) i) =
      -(fun i => root (Weights.point l.1 l.2.1 l.2.2.1 l.2.2.2 i)) := by
  have cancel (i : I4) (z : ℂ) : a.val i * z * star (a.val i) = z := by
    rw [mul_comm (a.val i), mul_assoc]
    change z * rel a a i = z
    rw [rel_self, mul_one]
  unfold node
  generalize_proofs h
  rcases project_cases _ h with hp | hp
  · left
    funext i
    rw [rel, hp]
    exact cancel i _
  · right
    funext i
    rw [rel, hp, Pi.neg_apply, Pi.neg_apply, neg_mul]
    exact congrArg Neg.neg (cancel i _)

private theorem same_sign_class {x y z : Phases} (hx : x = z ∨ x = -z)
    (hy : y = z ∨ y = -z) : x = y ∨ x = -y := by
  rcases hy with rfl | rfl
  · exact hx
  · rw [neg_neg]
    exact hx.symm

private theorem sign_symm {x y : Phases} (h : x = y ∨ x = -y) : y = x ∨ y = -x :=
  h.imp Eq.symm fun he => by rw [he, neg_neg]

private theorem point_injective : ∀ l m : Label,
    (∀ i, Weights.point l.1 l.2.1 l.2.2.1 l.2.2.2 i =
      Weights.point m.1 m.2.1 m.2.2.1 m.2.2.2 i) → l = m := by decide

theorem node_injective (a : Point) : Function.Injective (node a) := by
  intro l m e
  have hl := node_rel a l
  rw [e] at hl
  rcases same_sign_class (sign_symm hl) (sign_symm (node_rel a m)) with h | h
  · exact point_injective l m fun i => root_injective (congrFun h i)
  · exact (root_ne_neg _ _ (congrFun h 0)).elim

theorem node_ne (a : Point) (l : Label) : node a l ≠ a := by
  have nonzero : ∀ m : Label, ∃ i, Weights.point m.1 m.2.1 m.2.2.1 m.2.2.2 i ≠ 0 := by
    decide
  obtain ⟨i, hi⟩ := nonzero l
  intro e
  have h := node_rel a l
  rw [e] at h
  have he : root 0 = rel a a i := by simp
  rcases h with h | h
  · exact hi (root_injective ((congrFun h i).symm.trans he.symm))
  · exact root_ne_neg _ _ (he.trans (congrFun h i))

/-- A relative phase vector up to common sign determines the section representative. -/
private theorem rel_sign_inj {a x y : Point}
    (h : rel a x = rel a y ∨ rel a x = -rel a y) : x = y := by
  have recover (w : Point) (i : I4) : a.val i * rel a w i = w.val i := by
    calc
      _ = w.val i * rel a a i := by unfold rel; ac_rfl
      _ = _ := by simp
  rcases h with h | h
  · apply Subtype.ext
    funext i
    rw [← recover x i, ← recover y i, h]
  · exfalso
    apply no_opposite y x
    funext i
    rw [Pi.neg_apply, ← recover x i, ← recover y i, h, Pi.neg_apply, mul_neg]

/-- Recover a bit at a nonexceptional coordinate. At the exceptional coordinate
either bit can be used since it will be discarded. -/
private theorem lift_coord (z : ℂ) (hn : ‖z‖ = 1) (i j : I4)
    (hr : z.re = if j = i then 1 else -1 / 2) :
    ∃ b : Fin 2, z = root (if j = i then 0 else Weights.ternarySign b) := by
  have hs := (Complex.sq_norm_sub_sq_re z).symm
  rw [hn, hr] at hs
  by_cases h : j = i
  · simp only [h, ↓reduceIte] at hr hs ⊢
    have him : z.im = 0 := sq_eq_zero_iff.mp (by simpa using hs)
    exact ⟨0, Complex.ext hr him⟩
  · simp only [h, ↓reduceIte] at hr hs ⊢
    have heq : z.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [hs]
      norm_num [div_pow, Real.sq_sqrt]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hp | hm
    · exact ⟨0, Complex.ext hr (by simpa [Weights.ternarySign, root] using hp)⟩
    · have hne : (-1 : ZMod 3) ≠ 1 := by decide
      exact ⟨1, Complex.ext hr (by simpa [Weights.ternarySign, root, hne] using hm)⟩

private theorem encode (i : I4) (b : I4 → Fin 2) :
    ∃ l : Label, ∀ j, (if j = i then 0 else Weights.ternarySign (b j)) =
      Weights.point l.1 l.2.1 l.2.2.1 l.2.2.2 j := by
  fin_cases i
  · exact ⟨(0, b 1, b 2, b 3), by intro j; fin_cases j <;> rfl⟩
  · exact ⟨(1, b 0, b 2, b 3), by intro j; fin_cases j <;> rfl⟩
  · exact ⟨(2, b 0, b 1, b 3), by intro j; fin_cases j <;> rfl⟩
  · exact ⟨(3, b 0, b 1, b 2), by intro j; fin_cases j <;> rfl⟩

private theorem lift_case (a x : Point) (z : Phases) (i : I4)
    (hz : rel a x = z ∨ rel a x = -z)
    (hr : ∀ j : I4, (z j).re = if j = i then 1 else -1 / 2) :
    ∃ l, node a l = x := by
  have hn (j : I4) : ‖z j‖ = 1 := by
    rcases sign_symm hz with h | h <;> simp [h, rel_norm]
  choose b hb using fun j => lift_coord (z j) (hn j) i j (hr j)
  obtain ⟨l, hl⟩ := encode i b
  have he : z = fun j => root (Weights.point l.1 l.2.1 l.2.2.1 l.2.2.2 j) := by
    funext j
    rw [hb j, hl j]
  rw [he] at hz
  exact ⟨l, rel_sign_inj (same_sign_class (node_rel a l) hz)⟩

/-- Every zero of the translated test comes from a unique ternary label.
See `node_injective` for uniqueness. -/
theorem test_zero (a x : Point) (h : test a x = 0) : ∃ l, node a l = x := by
  have pos (i : I4) (hr : ∀ j : I4, C a j x = if j = i then 1 else -1 / 2) :=
    lift_case a x (rel a x) i (.inl rfl) hr
  have neg (i : I4) (hr : ∀ j : I4, C a j x = if j = i then -1 else 1 / 2) :
      ∃ l, node a l = x := by
    apply lift_case a x (-rel a x) i (.inr (neg_neg _).symm)
    intro j
    change -(C a j x) = _
    rw [hr]
    split <;> norm_num
  have hc := (Polynomial.eq_zero_iff (C_bound a x 0) (C_bound a x 1)
    (C_bound a x 2) (C_bound a x 3)).mp h
  rcases hc with h | h | h | h | h | h | h | h
  · exact pos 0 (by simpa [Fin.forall_fin_succ] using h)
  · exact pos 1 (by simpa [Fin.forall_fin_succ] using h)
  · exact pos 2 (by simpa [Fin.forall_fin_succ] using h)
  · exact pos 3 (by simpa [Fin.forall_fin_succ] using h)
  · exact neg 0 (by simpa [Fin.forall_fin_succ] using h)
  · exact neg 1 (by simpa [Fin.forall_fin_succ] using h)
  · exact neg 2 (by simpa [Fin.forall_fin_succ] using h)
  · exact neg 3 (by simpa [Fin.forall_fin_succ] using h)

end Torus

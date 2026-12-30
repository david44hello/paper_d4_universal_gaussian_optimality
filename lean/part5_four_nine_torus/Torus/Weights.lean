-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements


/-!
# The finite sign distributions in Part V.2–4

After removing the atom at zero, the four slices are indexed by the omitted
coordinate. Each sign bit is 0 for +1 and 1 for -1, in increasing coordinate
order. All moments below use the original atom masses.

The sixteen opposite pairs are the edges of a complete bipartite graph.
Its two vertex classes are the even and odd sign changes of the last three
coordinates of C. The moment equations give an additive edge table, so a
single minimum suffices to obtain nonnegative vertex weights.
-/

@[expose] public section

namespace Torus.Weights

abbrev Slice := Fin 2 → Fin 2 → Fin 2 → ℝ

def sign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

def moment (f g : Slice) : ℝ := ∑ a, ∑ b, ∑ c, f a b c * g a b c

def pairAB (f : Slice) : ℝ := moment f fun a b _ => sign a * sign b
def pairAC (f : Slice) : ℝ := moment f fun a _ c => sign a * sign c
def pairBC (f : Slice) : ℝ := moment f fun _ b c => sign b * sign c

/-- The pair subscripts refer to the original coordinates, numbered from zero. -/
structure Constraints (w : Fin 4 → Slice) : Prop where
  nonneg : ∀ i a b c, 0 ≤ w i a b c
  mass : ∀ i, (∑ a, ∑ b, ∑ c, w i a b c) = 2 / 9
  singleA : ∀ i, moment (w i) (fun a _ _ => sign a) = 0
  singleB : ∀ i, moment (w i) (fun _ b _ => sign b) = 0
  singleC : ∀ i, moment (w i) (fun _ _ c => sign c) = 0
  triple : ∀ i, moment (w i) (fun a b c => sign a * sign b * sign c) = 0
  pair01 : pairAB (w 2) + pairAB (w 3) = 0
  pair02 : pairAB (w 1) + pairAC (w 3) = 0
  pair03 : pairAC (w 1) + pairAC (w 2) = 0
  pair12 : pairAB (w 0) + pairBC (w 3) = 0
  pair13 : pairAC (w 0) + pairBC (w 2) = 0
  pair23 : pairBC (w 0) + pairBC (w 1) = 0

variable {w : Fin 4 → Slice}

/-- The four odd moments identify the masses of opposite sign triples. -/
theorem Constraints.opposite (h : Constraints w) (i : Fin 4) (a b c : Fin 2) :
    w i a (b + a) (c + a) = w i 0 b c := by
  have ha := h.singleA i
  have hb := h.singleB i
  have hc := h.singleC i
  have ht := h.triple i
  simp [moment, Fin.sum_univ_two, sign] at ha hb hc ht
  fin_cases a
  · simp
  fin_cases b <;> fin_cases c <;> norm_num <;> linarith only [ha, hb, hc, ht]

/-- The four representatives of a slice and their three two-sign marginals. -/
private theorem slice_eqs (h : Constraints w) (i : Fin 4) :
    w i 0 0 0 + w i 0 0 1 + w i 0 1 0 + w i 0 1 1 = 1 / 9 ∧
    pairAB (w i) = 4 * (w i 0 0 0 + w i 0 0 1) - 2 / 9 ∧
    pairAC (w i) = 4 * (w i 0 0 0 + w i 0 1 0) - 2 / 9 ∧
    pairBC (w i) = 4 * (w i 0 0 0 + w i 0 1 1) - 2 / 9 := by
  have h00 : w i 1 1 1 = w i 0 0 0 := h.opposite i 1 0 0
  have h01 : w i 1 1 0 = w i 0 0 1 := h.opposite i 1 0 1
  have h10 : w i 1 0 1 = w i 0 1 0 := h.opposite i 1 1 0
  have h11 : w i 1 0 0 = w i 0 1 1 := h.opposite i 1 1 1
  have hm := h.mass i
  simp [pairAB, pairAC, pairBC, moment, Fin.sum_univ_two, sign, h00, h01, h10, h11] at hm ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hm]

/-- Insert the zero at the omitted coordinate, leaving the other signs in order. -/
def point (i : Fin 4) (a b c : Fin 2) : Fin 4 → ZMod 3 :=
  let x := ternarySign a
  let y := ternarySign b
  let z := ternarySign c
  ![![0, x, y, z], ![x, 0, y, z], ![x, y, 0, z], ![x, y, z, 0]] i

/-- Membership of a ternary point in a signed copy of C. -/
def SignedC (v : Variant) (x : Fin 4 → ZMod 3) : Prop :=
  x 2 = ternarySign v.2.1 * (x 0 + ternarySign v.1 * x 1) ∧
  x 3 = ternarySign v.2.2 * (x 0 - ternarySign v.1 * x 1)

instance (v : Variant) (x : Fin 4 → ZMod 3) : Decidable (SignedC v x) := by
  unfold SignedC
  infer_instance

theorem eq_codeword_iff (v : Variant) (x : Fin 4 → ZMod 3) (s t : ZMod 3) :
    x = codeword v s t ↔ SignedC v x ∧ x 0 = s ∧ ternarySign v.1 * x 1 = t := by
  have inv (t : ZMod 3) : ternarySign v.1 * (ternarySign v.1 * t) = t := by
    unfold ternarySign
    split <;> simp
  constructor
  · rintro rfl
    simp [SignedC, codeword, inv]
  · rintro ⟨⟨h₂, h₃⟩, rfl, rfl⟩
    funext i
    fin_cases i
    · rfl
    · exact (inv _).symm
    · exact h₂
    · exact h₃

theorem signedC_iff (v : Variant) (x : Fin 4 → ZMod 3) :
    SignedC v x ↔ ∃ s t, x = codeword v s t := by
  simp [eq_codeword_iff]

/-- The mass assigned to a ternary vector by a single uniform variant. -/
noncomputable def uniformWeight (v : Variant) (x : Fin 4 → ZMod 3) : ℝ :=
  if SignedC v x then 1 / 9 else 0

/-- Each point mass is the sum of its contributions from the nine parameter pairs. -/
theorem uniformWeight_eq_sum (v : Variant) (x : Fin 4 → ZMod 3) :
    uniformWeight v x =
      ∑ s, ∑ t, if x = codeword v s t then (1 : ℝ) / 9 else 0 := by
  simp [uniformWeight, eq_codeword_iff, ite_and, Finset.sum_ite_irrel]

@[simp] theorem uniformWeight_zero (v : Variant) : uniformWeight v 0 = 1 / 9 := by
  simp [uniformWeight, SignedC]

theorem mixture_zero {p : Variant → ℝ} (hp : (∑ v, p v) = 1) :
    (∑ v, p v * uniformWeight v 0) = 1 / 9 := by
  simp [← Finset.sum_mul, hp]

private def even : Fin 4 → Variant := ![(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
private def odd : Fin 4 → Variant := ![(1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- An edge carries the zero position and the last two bits of the
representative whose first bit is zero. -/
private def label : Fin 4 → Fin 4 → Fin 4 × Fin 2 × Fin 2 :=
  ![![(0, 0, 1), (1, 0, 0), (2, 1, 1), (3, 0, 1)],
    ![(1, 1, 1), (0, 1, 0), (3, 0, 0), (2, 1, 0)],
    ![(2, 0, 0), (3, 1, 1), (0, 1, 1), (1, 0, 1)],
    ![(3, 1, 0), (2, 0, 1), (1, 1, 0), (0, 0, 0)]]

private theorem covers : ∀ q : Fin 4 × Fin 2 × Fin 2, ∃ r s, label r s = q := by
  decide

private theorem disjoint : ∀ r s, even r ≠ odd s := by decide

private theorem incidence : ∀ (r s : Fin 4) (a : Fin 2) (v : Variant),
    let q := label r s
    SignedC v (point q.1 a (q.2.1 + a) (q.2.2 + a)) ↔ v = even r ∨ v = odd s := by
  decide

private def table (w : Fin 4 → Slice) (r s : Fin 4) : ℝ :=
  let q := label r s
  w q.1 0 q.2.1 q.2.2

/-- Equal slice totals and the six pair equations make all mixed differences zero. -/
private theorem additive (h : Constraints w) (r s : Fin 4) :
    table w r s + table w 0 0 = table w r 0 + table w 0 s := by
  obtain ⟨m0, a0, b0, c0⟩ := slice_eqs h 0
  obtain ⟨m1, a1, b1, c1⟩ := slice_eqs h 1
  obtain ⟨m2, a2, b2, c2⟩ := slice_eqs h 2
  obtain ⟨m3, a3, b3, c3⟩ := slice_eqs h 3
  have e01 := h.pair01
  have e02 := h.pair02
  have e03 := h.pair03
  have e12 := h.pair12
  have e13 := h.pair13
  have e23 := h.pair23
  rw [a2, a3] at e01
  rw [a1, b3] at e02
  rw [b1, b2] at e03
  rw [a0, c3] at e12
  rw [b0, c2] at e13
  rw [c0, c1] at e23
  fin_cases r <;> fin_cases s <;> simp [table, label, add_comm] <;>
    linarith only [m0, m1, m2, m3, e01, e02, e03, e12, e13, e23]

/-- Choose the smallest row potential to be zero. The column potentials
are now entries of this row and hence nonnegative as well. -/
private theorem split_table (h : Constraints w) :
    ∃ R S : Fin 4 → ℝ, (∀ r, 0 ≤ R r) ∧ (∀ s, 0 ≤ S s) ∧
      ∀ r s, table w r s = R r + S s := by
  obtain ⟨k, hk⟩ := Finite.exists_min (fun r => table w r 0)
  refine ⟨fun r => table w r 0 - table w k 0, table w k, fun r => sub_nonneg.mpr (hk r),
    fun s => h.nonneg _ _ _ _, ?_⟩
  intro r s
  linear_combination additive h r s - additive h k s

/-- Return the two vertex lists to their natural bit indices and undo the
factor of 1/9 in the uniform distribution on each variant. -/
private def coeff (R S : Fin 4 → ℝ) (v : Variant) : ℝ :=
  9 * ![![![R 0, S 3], ![S 2, R 1]], ![![S 1, R 2], ![R 3, S 0]]] v.1 v.2.1 v.2.2

private theorem coeff_even (R S : Fin 4 → ℝ) (r : Fin 4) :
    coeff R S (even r) = 9 * R r := by fin_cases r <;> rfl

private theorem coeff_odd (R S : Fin 4 → ℝ) (s : Fin 4) :
    coeff R S (odd s) = 9 * S s := by fin_cases s <;> rfl

private theorem coeff_nonneg {R S : Fin 4 → ℝ} (hR : ∀ r, 0 ≤ R r) (hS : ∀ s, 0 ≤ S s)
    (v : Variant) : 0 ≤ coeff R S v := by
  have exhaustive : ∀ u : Variant, (∃ r, u = even r) ∨ (∃ s, u = odd s) := by decide
  rcases exhaustive v with ⟨r, rfl⟩ | ⟨s, rfl⟩
  · rw [coeff_even]
    exact mul_nonneg (by norm_num) (hR r)
  · rw [coeff_odd]
    exact mul_nonneg (by norm_num) (hS s)

private theorem coeff_sum (h : Constraints w) {R S : Fin 4 → ℝ}
    (hsplit : ∀ r s, table w r s = R r + S s) :
    ∑ v, coeff R S v = 1 := by
  have diag : table w 3 3 + table w 0 0 + table w 1 1 + table w 2 2 = 1 / 9 :=
    (slice_eqs h 0).1
  simp only [hsplit] at diag
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, coeff]
  linear_combination 9 * diag

private theorem edge_mass (R S : Fin 4 → ℝ) (r s : Fin 4) (a : Fin 2) :
    let q := label r s
    let x := point q.1 a (q.2.1 + a) (q.2.2 + a)
    (∑ v, coeff R S v * uniformWeight v x) = R r + S s := by
  intro q x
  have hf : Finset.univ.filter (fun v => SignedC v x) = {even r, odd s} := by
    ext v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using incidence r s a v
  simp only [uniformWeight, mul_ite, mul_zero, ← Finset.sum_filter, hf,
    Finset.sum_pair (disjoint r s), coeff_even, coeff_odd]
  ring

/-- The finite part of the quadrature classification. The same eight mixture
coefficients recover the actual masses of all 32 ternary points with one zero. -/
theorem decompose (w : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℝ) (h : Constraints w) :
    ∃ p : Variant → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
      ∀ i a b c, w i a b c = ∑ v, p v * uniformWeight v (point i a b c) := by
  obtain ⟨R, S, hR, hS, hsplit⟩ := split_table h
  refine ⟨coeff R S, coeff_nonneg hR hS, coeff_sum h hsplit, ?_⟩
  intro i a b c
  obtain ⟨r, s, hrs⟩ := covers (i, b - a, c - a)
  have hedge := edge_mass R S r s a
  have hentry := hsplit r s
  simp only [table, hrs, sub_add_cancel] at hedge hentry
  have hopp := h.opposite i a (b - a) (c - a)
  simp only [sub_add_cancel] at hopp
  exact hopp.trans (hentry.trans hedge.symm)

end Torus.Weights

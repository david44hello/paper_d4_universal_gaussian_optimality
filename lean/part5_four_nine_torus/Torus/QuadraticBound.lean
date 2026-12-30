-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.QuadraticHessian

/-! # Part V.5. A uniform lower bound on the normalized cosine cube -/

@[expose] public section
noncomputable section
namespace Torus.Quadratic
open Chamber Filter Set Topology

/-- By a permutation and a possible common negation, we may put a coordinate
of largest absolute value first and make it positive or zero. -/
def Oriented (u : Vec) := ∀ i, |u i| ≤ u 0

/-- Comparable to squared angular distance from the distinguished zero. -/
def size (u : Vec) :=
  1 - u 0 + (u 1 + 1/2)^2 + (u 2 + 1/2)^2 + (u 3 + 1/2)^2

theorem size_nonneg {u : Vec} (hu : u ∈ cube) : 0 ≤ size u := by
  have h : 0 ≤ 1 - u 0 := sub_nonneg.mpr (hu.2 0)
  unfold size
  positivity

@[simp] theorem size_base : size base = 0 := by norm_num [size, base]

/-- Realize the normalized tuple in the chosen section, so that the full
supporting plane hypothesis applies also to limits of such tuples. -/
private theorem realize {u : Vec} (hu : u ∈ cube) (ho : Oriented u) :
    ∃ x : Point, cosines (x, origin) = u := by
  let w : Phases := fun i ↦ ⟨u i, Real.sqrt (1-u i^2)⟩
  have hn (i : I4) : ‖w i‖ = 1 := by
    have h : 0 ≤ 1-u i^2 := by
      have hh := cube_iff.mp hu i
      nlinarith [hh.1, hh.2]
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [w, Real.sq_sqrt h]
  have hw : Upper (w 0) := by
    rcases ((abs_nonneg _).trans (ho 0)).eq_or_lt with h|h
    · exact Or.inr ⟨h.symm, Real.sqrt_nonneg _⟩
    · exact Or.inl h
  refine ⟨⟨w, hn, hw⟩, ?_⟩
  funext i
  simp [cosines, Torus.C, rel, origin, w]

variable {q B : ℝ} {u : Vec}

theorem oriented_gap (h : SupportingPlane q B) (hu : u ∈ cube) (ho : Oriented u) :
    0 ≤ gap q B u ∧ (gap q B u = 0 → u = base) := by
  obtain ⟨x, hx⟩ := realize hu ho
  have he : gap q B u = residual q B (x, origin) := hx ▸ gap_residual q B x origin
  rw [he]
  refine ⟨h.below _, fun hz ↦ ?_⟩
  have ht := (h.contact (x,origin)).mp hz
  have hs := (Polynomial.eq_zero_iff (C_bound origin x 0) (C_bound origin x 1)
    (C_bound origin x 2) (C_bound origin x 3)).mp ht
  have hc (i : I4) : Torus.C origin i x = u i := congrFun hx i
  simp only [hc] at hs
  have h0 := (abs_nonneg _).trans (ho 0)
  have h1 := (abs_le.mp (ho 1)).1
  have h2 := (abs_le.mp (ho 2)).1
  have h3 := (abs_le.mp (ho 3)).1
  rcases hs with h|h|h|h|h|h|h|h
  · funext i
    fin_cases i <;> simp [base, h.1, h.2.1, h.2.2.1, h.2.2.2]
  all_goals rcases h with ⟨a,b,c,d⟩; linarith

/-! Normalization of nonzero displacements. -/

private theorem normalized {t : ℝ} (hu : u ∈ cube) (ht : 0 < t) (he : size u = t^2) :
    ∃ v ∈ cube, 0 ≤ v 0 ∧ mass v = 1 ∧ path t v = u := by
  let v : Vec := ![(1-u 0)/t^2, (u 1+1/2)/t, (u 2+1/2)/t, (u 3+1/2)/t]
  have h0 : 0 ≤ v 0 := div_nonneg (sub_nonneg.mpr (hu.2 0)) (sq_nonneg _)
  have hm : mass v = 1 := by
    unfold size at he
    norm_num [mass, v]
    field_simp
    linarith only [he]
  have hv : v ∈ cube := by
    unfold mass at hm
    rw [cube_iff]
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide +revert) with rfl|rfl|rfl|rfl <;>
      constructor <;>
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  refine ⟨v, hv, h0, hm, ?_⟩
  rw [path_eq]
  funext i
  fin_cases i <;> simp [v, ht.ne', mul_div_cancel₀] <;> field_simp <;> ring

/-- All assumptions on a single pair of parameters. -/
structure Valid (q B : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  plane : SupportingPlane q B
  rows : Rows q B

/-- A sequence with vanishing ratio would converge to the unique normalized
contact point, where its limiting direction has strictly positive form. -/
private theorem no_collapse {Q B' e : ℕ → ℝ} {U V : ℕ → Vec} {v : Vec}
    (h : Valid q B) (hQ : Tendsto Q atTop (𝓝 q)) (hB : Tendsto B' atTop (𝓝 B))
    (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v))
    (he : Tendsto e atTop (𝓝 0)) (hu : u ∈ cube)
    (hm : ∀ i, U i ∈ cube) (ho : ∀ i, Oriented (U i))
    (hp : ∀ i, 0 < Real.sqrt (size (U i))) (hv : ∀ i, 0 ≤ V i 0)
    (hM : ∀ i, mass (V i) = 1)
    (hpath : ∀ i, path (Real.sqrt (size (U i))) (V i) = U i)
    (hbad : ∀ i, gap (Q i) (B' i) (U i) < e i * size (U i)) : False := by
  have hor : Oriented u := fun j ↦
    le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hU j).abs (tendsto_pi_nhds.mp hU 0)
      (Eventually.of_forall fun i ↦ ho i j)
  have hs := ((show Continuous size by unfold size; fun_prop).tendsto u).comp hU
  have hg : Tendsto (fun i ↦ gap (Q i) (B' i) (U i)) atTop (𝓝 (gap q B u)) :=
    (tendsto_F h.pos h.lt hu hQ hB hU (Eventually.of_forall hm)).sub
      (tendsto_F h.pos h.lt base_mem hQ hB tendsto_const_nhds
        (Eventually.of_forall fun _ ↦ base_mem))
  have hzero : gap q B u ≤ 0 := by
    simpa only [zero_mul] using le_of_tendsto_of_tendsto hg (he.mul hs)
      (Eventually.of_forall fun i ↦ (hbad i).le)
  have hbase := oriented_gap h.plane hu hor
  have hub := hbase.2 (le_antisymm hzero hbase.1)
  let t i := Real.sqrt (size (U i))
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [hub, size_base, Real.sqrt_zero] using! hs.sqrt
  have hm' : ∀ᶠ i in atTop, path (t i) (V i) ∈ cube :=
    Eventually.of_forall fun i ↦ (hpath i).symm ▸ hm i
  have hall := tendsto_expansion h.pos h.lt hQ hB ht hV (Eventually.of_forall hp) hm'
  have hle : form q B v ≤ 0 := by
    have he' : Tendsto (fun i ↦ 2 * e i) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2:ℝ))).mul he
    apply le_of_tendsto_of_tendsto hall he'
    refine Eventually.of_forall fun i ↦ ?_
    rw [div_le_iff₀ (sq_pos_of_pos (hp i)), hpath, Real.sq_sqrt (size_nonneg (hm i))]
    linarith only [hbad i]
  have hv0 := ge_of_tendsto (tendsto_pi_nhds.mp hV 0) (Eventually.of_forall hv)
  have hv1 : mass v = 1 := tendsto_nhds_unique
    (((show Continuous mass by unfold mass; fun_prop).tendsto v).comp hV)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ (hM i).symm))
  exact (form_pos h.pos h.lt h.rows hv0 hv1).not_ge hle

private theorem compact_seq {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hK : ∀ p ∈ K, Valid p.1 p.2) (P : ℕ → ℝ × ℝ) (U V : ℕ → Vec) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hP : ∀ n, P n ∈ K)
    (hU : ∀ n, U n ∈ cube) (hV : ∀ n, V n ∈ cube) (ho : ∀ n, Oriented (U n))
    (ht : ∀ n, 0 < Real.sqrt (size (U n))) (hv : ∀ n, 0 ≤ V n 0)
    (hM : ∀ n, mass (V n) = 1)
    (hpath : ∀ n, path (Real.sqrt (size (U n))) (V n) = U n)
    (hg : ∀ n, gap (P n).1 (P n).2 (U n) < e n * size (U n)) : False := by
  have hcube : IsCompact cube := isCompact_Icc
  obtain ⟨⟨p,u,v⟩, hm, φ, hφ, hl⟩ := (hc.prod (hcube.prod hcube)).tendsto_subseq
    (x := fun n ↦ (P n, U n, V n)) (fun n ↦ ⟨hP n,hU n,hV n⟩)
  exact no_collapse (Q := fun i ↦ (P (φ i)).1) (B' := fun i ↦ (P (φ i)).2)
    (U := U ∘ φ) (V := V ∘ φ) (u := u) (v := v) (e := e ∘ φ)
    (hK p hm.1) hl.fst_nhds.fst_nhds hl.fst_nhds.snd_nhds
    hl.snd_nhds.fst_nhds hl.snd_nhds.snd_nhds
    (he.comp hφ.tendsto_atTop) hm.2.1 (fun i ↦ hU (φ i)) (fun i ↦ ho (φ i))
    (fun i ↦ ht (φ i)) (fun i ↦ hv (φ i)) (fun i ↦ hM (φ i))
    (fun i ↦ hpath (φ i)) (fun i ↦ hg (φ i))

/-- A compact set of valid pairs allows either slope at a switching point.
No continuous selection and no prior uniformity of the row bounds are needed. -/
theorem compact_bound {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hK : ∀ p ∈ K, Valid p.1 p.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ u ∈ cube, Oriented u → c * size u ≤ gap p.1 p.2 u := by
  by_contra! h
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have ep (n) : 0 < e n := by unfold e; positivity
  choose P hP U hU ho hg using fun n ↦ h (e n) (ep n)
  have hp (n) : 0 < size (U n) := by
    have hle := (oriented_gap (hK _ (hP n)).plane (hU n) (ho n)).1
    exact pos_of_mul_pos_right (hle.trans_lt (hg n)) (ep n).le
  have ht n := Real.sqrt_pos.mpr (hp n)
  choose V hV hv hM hpath using fun n ↦
    normalized (hU n) (ht n) (Real.sq_sqrt (hp n).le).symm
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact compact_seq hc hK P U V e he hP hU hV ho ht hv hM hpath hg

end Torus.Quadratic

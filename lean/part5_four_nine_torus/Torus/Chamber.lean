-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

/-!
# The three-curve reduction (Part III)

The coordinates of `phases a b c d` are cosines, and a full turn has length one.
The linear classification `classify` uses only the tests for three distinct
interior values and for two repeated pairs. The other local exclusions enter
separately, after classification.
-/

namespace Torus.Chamber

open Set

abbrev Vec := Fin 4 → ℝ

def cube : Set Vec := Icc (fun _ => -1) (fun _ => 1)

noncomputable def C (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)

noncomputable def phases (a b c d : ℝ) : Vec := ![C a, C b, C c, C d]

/-- Cosines of the four rows of the Hadamard transform. -/
noncomputable def hadamard (a b c d : ℝ) : Vec :=
  phases ((a + b + c + d) / 2) ((a + b - c - d) / 2)
    ((a - b + c - d) / 2) ((a - b - c + d) / 2)

@[simp] theorem C_zero : C 0 = 1 := by simp [C]

@[simp] theorem C_half : C (1/2) = -1 := by
  unfold C
  rw [show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_pi]

@[simp] theorem C_quarter : C (1/4) = 0 := by
  unfold C
  rw [show 2 * Real.pi * (1/4) = Real.pi / 2 by ring, Real.cos_pi_div_two]

@[simp] theorem C_sixth : C (1/6) = 1/2 := by
  unfold C
  rw [show 2 * Real.pi * (1/6) = Real.pi / 3 by ring, Real.cos_pi_div_three]

theorem C_compl (t : ℝ) : C (1/2 - t) = -C t := by
  unfold C
  rw [show 2 * Real.pi * (1/2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.cos_pi_sub]

theorem C_double (t : ℝ) : C (2*t) = 2 * C t ^ 2 - 1 := by
  unfold C
  rw [show 2 * Real.pi * (2*t) = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]

theorem C_lt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/2) (hab : a < b) : C b < C a := by
  have hp : 0 < 2 * Real.pi := by positivity
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hp.le ha)
    ((mul_le_mul_of_nonneg_left hb hp.le).trans_eq (by ring))
    (mul_lt_mul_of_pos_left hab hp)

theorem C_mem (t : ℝ) : C t ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc _

theorem C_interior {t : ℝ} (h : 0 < t) (k : t < 1/2) : C t ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · simpa only [C_half] using C_lt h.le le_rfl k
  · simpa only [C_zero] using C_lt le_rfl k.le h

theorem C_positive {t : ℝ} (h : 0 ≤ t) (k : t < 1/4) : 0 < C t := by
  simpa only [C_quarter] using C_lt h (by norm_num) k

theorem phases_mem (a b c d : ℝ) : phases a b c d ∈ cube := by
  constructor <;> intro i <;> fin_cases i
  · exact (C_mem a).1
  · exact (C_mem b).1
  · exact (C_mem c).1
  · exact (C_mem d).1
  · exact (C_mem a).2
  · exact (C_mem b).2
  · exact (C_mem c).2
  · exact (C_mem d).2

structure Region (a b c d : ℝ) : Prop where
  top : a ≤ 1/2
  dominant : b + c + d ≤ a
  bc : c ≤ b
  cd : d ≤ c
  bot : 0 ≤ d

/-- The two interior tests of §1, expressed at cosine tuples. -/
def NoThree (u : Vec) : Prop :=
  ∀ i j k, -1 < u i → u i < u j → u j < u k → u k < 1 → False

def NoPairs (u : Vec) : Prop :=
  ∀ x y : ℝ, -1 < x → x < y → y < 1 → u = ![x,x,y,y] → False

private theorem three {a b c : ℝ} {u : Vec} (h : NoThree u)
    (i j k : Fin 4) (hi : u i = C a) (hj : u j = C b) (hk : u k = C c)
    (ha : a < 1/2) (hab : b < a) (hbc : c < b) (hc : 0 < c) : False := by
  specialize h i j k
  rw [hi, hj, hk] at h
  exact h (C_interior (by linarith) ha).1 (C_lt (by linarith) ha.le hab)
    (C_lt hc.le (by linarith) hbc) (C_interior hc (by linarith)).2

/-- In the strict part of the chamber the first transformed angle is
strictly largest. Comparing rows 1, 2, 4 forces b = d. -/
theorem equal_of_strict {a b c d : ℝ} (hr : Region a b c d)
    (hc : 0 < c) (hs : b + c + d < a)
    (hh : NoThree (hadamard a b c d)) : b = d := by
  obtain ⟨ha, _, hbc, hcd, hd⟩ := hr
  by_contra h
  have hdb : d < b := lt_of_le_of_ne (hcd.trans hbc) (Ne.symm h)
  unfold hadamard at hh
  exact three (a := (a+b+c+d)/2) (b := (a+b-c-d)/2) (c := (a-b-c+d)/2)
    hh 0 1 3 rfl rfl rfl (by linarith) (by linarith) (by linarith) (by linarith)

/-- Every branch left by the two interior tests. The endpoints of the
positive arc belong to other branches. The origin is included on the axis. -/
inductive Branch : ℝ → ℝ → ℝ → ℝ → Prop
  | first {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/6)) : Branch (1/2) t t t
  | secondLeft {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/4)) :
      Branch (1/2) t t (1/2 - 2*t)
  | secondRight {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/4)) :
      Branch (1/2) (1/2 - 2*t) t t
  | third {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/4)) : Branch (1/2) (1/2 - t) t 0
  | triple {a t : ℝ} (ht : 0 < t) (hle : 3*t ≤ a) (ha : a < 1/2) : Branch a t t t
  | positive {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/4)) : Branch (2*t) t t 0
  | twoZero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1/2)) : Branch a a 0 0
  | axis {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (1/2)) : Branch a 0 0 0

private theorem classify_zero {a b : ℝ} (hr : Region a b 0 0)
    (hp : NoPairs (hadamard a b 0 0)) : Branch a b 0 0 := by
  obtain ⟨ha, hdom, hb, _, _⟩ := hr
  rcases hb.eq_or_lt with h | h
  · subst b
    rcases ha.eq_or_lt with rfl | k
    · exact .first ⟨le_rfl, by norm_num⟩
    · exact .axis ⟨by linarith, k⟩
  have hba : b ≤ a := by linarith
  rcases hba.eq_or_lt with rfl | k
  · rcases ha.eq_or_lt with rfl | h'
    · simpa only [sub_zero] using (Branch.third (t := 0) ⟨le_rfl, by norm_num⟩)
    · exact .twoZero ⟨h, h'⟩
  have hs : (a+b)/2 < 1/2 := by linarith
  have hd : 0 < (a-b)/2 := by linarith
  exfalso
  refine hp (C ((a+b)/2)) (C ((a-b)/2)) (C_interior (by linarith) hs).1
    (C_lt hd.le hs.le (by linarith)) (C_interior hd (by linarith)).2 ?_
  simp only [hadamard, phases, add_zero, sub_zero]

/-- Part III §2. Each interior restriction is needed only in the indicated
frame. There is no generic-position hypothesis. -/
theorem classify {a b c d : ℝ} (hr : Region a b c d)
    (h : NoThree (phases a b c d)) (hh : NoThree (hadamard a b c d))
    (hp : NoPairs (hadamard a b c d)) : Branch a b c d := by
  obtain ⟨ha, hs, hbc, hcd, hd⟩ := hr
  rcases (hd.trans hcd).eq_or_lt with h0 | hc
  · have : d = 0 := by linarith
    subst c d
    exact classify_zero ⟨ha, hs, hbc, hcd, hd⟩ hp
  have hba : b < a := by linarith
  rcases ha.eq_or_lt with rfl | ha'
  · rcases hs.eq_or_lt with he | hlt
    · rcases hd.eq_or_lt with rfl | hd'
      · rw [show b = 1/2 - c by linarith]
        exact .third ⟨hc.le, by linarith⟩
      rcases hbc.eq_or_lt with rfl | hcb
      · rw [show d = 1/2 - 2*c by linarith]
        exact .secondLeft ⟨hc, by linarith⟩
      rcases hcd.eq_or_lt with rfl | hdc
      · rw [show b = 1/2 - 2*d by linarith]
        exact .secondRight ⟨hd', by linarith⟩
      exact (three (a := b) (b := c) (c := d) h 1 2 3 rfl rfl rfl hba hcb hdc hd').elim
    · have he := equal_of_strict ⟨ha, hs, hbc, hcd, hd⟩ hc hlt hh
      have : c = d := by linarith
      subst b c
      exact .first ⟨hd, by linarith⟩
  · rcases hbc.eq_or_lt with rfl | hcb
    · rcases hd.eq_or_lt with rfl | hd'
      · have he : a = 2*c := by
          rcases hs.eq_or_lt with he | hlt
          · linarith
          · have := equal_of_strict ⟨ha, hs, hbc, hcd, hd⟩ hc hlt hh
            linarith
        rw [he]
        exact .positive ⟨hc, by linarith⟩
      rcases hcd.eq_or_lt with rfl | hdc
      · exact .triple hd' (by linarith) ha'
      exact (three (a := a) (b := c) (c := d) h 0 1 3 rfl rfl rfl ha' hba hdc hd').elim
    · exact (three (a := a) (b := b) (c := c) h 0 1 2 rfl rfl rfl ha' hba hcb hc).elim

/-! ## Reaching the chamber

Sort phases in [0, 1/2]. Complementing all four and reversing their order
reduces the sum to at most one. If the top coordinate is still too small,
one Hadamard transform and taking the absolute value of its last row suffice.
This also tracks the inverse images of the target explicitly.
-/

structure Symmetries (F : Vec → ℝ) : Prop where
  perm : ∀ (u : Vec) (σ : Equiv.Perm (Fin 4)), F (u ∘ σ) = F u
  neg : ∀ u, F (-u) = F u
  had : ∀ a b c d, F (hadamard a b c d) = F (phases a b c d)

noncomputable def targetVec : Vec := ![-1, 1/2, 1/2, 1/2]

def Target (u : Vec) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), u ∘ σ = targetVec ∨ u ∘ σ = -targetVec

def Canonical (a b c d : ℝ) : Prop :=
  a = 1/2 ∧ b = 1/6 ∧ c = 1/6 ∧ d = 1/6

theorem target_of_perm {u : Vec} {σ : Equiv.Perm (Fin 4)} (h : Target (u ∘ σ)) :
    Target u := by
  obtain ⟨τ, h⟩ := h
  exact ⟨τ.trans σ, h⟩

theorem target_of_neg {u : Vec} (h : Target (-u)) : Target u := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ, ?_⟩
  change -(u ∘ σ) = targetVec ∨ -(u ∘ σ) = -targetVec at h
  rcases h with h | h
  · exact Or.inr (neg_eq_iff_eq_neg.mp h)
  · exact Or.inl (neg_injective h)

theorem target_of_canonical {a b c d : ℝ} (h : Canonical a b c d) : Target (phases a b c d) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨Equiv.refl _, Or.inl ?_⟩
  change phases _ _ _ _ = _
  simp only [phases, C_half, C_sixth, targetVec]

private theorem target_thirds : Target (phases (1/3) (1/3) (1/3) 0) := by
  have ht : C (1/3) = -(1/2) := by
    rw [show (1:ℝ)/3 = 1/2 - 1/6 by norm_num, C_compl, C_sixth]
  refine ⟨Fin.revPerm, Or.inr ?_⟩
  simp only [phases, ht, C_zero, targetVec]
  funext i
  fin_cases i
  · change (1:ℝ) = -(-1)
    norm_num
  all_goals rfl

private theorem C_abs (t : ℝ) : C |t| = C t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp only [C, mul_neg, Real.cos_neg]

/-- The chamber exists with the same objective value, and landing at
the canonical target forces the original vector to be a signed target. -/
def Reaches (F : Vec → ℝ) (u : Vec) : Prop :=
  ∃ a b c d, Region a b c d ∧ F u = F (phases a b c d) ∧
    (Canonical a b c d → Target u)

private theorem reaches_short {F : Vec → ℝ} (sym : Symmetries F)
    {a b c d : ℝ} (ha : a ≤ 1/2) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hs : a+b+c+d ≤ 1) : Reaches F (phases a b c d) := by
  rcases le_or_gt (b+c+d) a with h | h
  · exact ⟨a, b, c, d, ⟨ha, h, hbc, hcd, hd⟩, rfl, target_of_canonical⟩
  refine ⟨(a+b+c+d)/2, (a+b-c-d)/2, (a-b+c-d)/2, |(a-b-c+d)/2|, ?_, ?_, ?_⟩
  · constructor
    · linarith
    · rcases le_total 0 ((a-b-c+d)/2) with k | k
      · rw [abs_of_nonneg k]; linarith
      · rw [abs_of_nonpos k]; linarith
    · linarith
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_nonneg _
  · rw [← sym.had]
    simp only [hadamard, phases, C_abs]
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    rcases le_total 0 ((a-b-c+d)/2) with k | k
    · rw [abs_of_nonneg k] at h₃
      linarith
    · rw [abs_of_nonpos k] at h₃
      rw [show a = 1/3 by linarith, show b = 1/3 by linarith,
        show c = 1/3 by linarith, show d = 0 by linarith]
      exact target_thirds

theorem reaches_sorted {F : Vec → ℝ} (sym : Symmetries F)
    {a b c d : ℝ} (ha : a ≤ 1/2) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) : Reaches F (phases a b c d) := by
  rcases le_or_gt (a+b+c+d) 1 with hs | hs
  · exact reaches_short sym ha hab hbc hcd hd hs
  have hr := reaches_short sym (a := 1/2-d) (b := 1/2-c) (c := 1/2-b) (d := 1/2-a)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have he : phases (1/2-d) (1/2-c) (1/2-b) (1/2-a) =
      -(phases a b c d ∘ Fin.revPerm) := by
    simp only [phases, C_compl]
    funext i
    fin_cases i <;> rfl
  rw [he] at hr
  obtain ⟨p, q, r, s, hreg, hf, ht⟩ := hr
  rw [sym.neg, sym.perm] at hf
  exact ⟨p, q, r, s, hreg, hf, fun e => target_of_perm (target_of_neg (ht e))⟩

theorem exists_phase {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ a ∈ Icc (0 : ℝ) (1/2), C a = x := by
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := Real.surjOn_cos hx
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨z / (2 * Real.pi), ⟨div_nonneg hz hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩, ?_⟩
  rw [C, mul_div_cancel₀ _ hp.ne']

theorem reaches_chamber {F : Vec → ℝ} (sym : Symmetries F) {u : Vec} (hu : u ∈ cube) :
    Reaches F u := by
  choose t ht he using fun i : Fin 4 => exists_phase (x := u i) ⟨hu.1 i, hu.2 i⟩
  let σ := Tuple.sortDesc t
  have h : Antitone (t ∘ σ) := Tuple.antitone_sortDesc t
  have hr := reaches_sorted sym (a := t (σ 0)) (b := t (σ 1)) (c := t (σ 2)) (d := t (σ 3))
    (ht _).2 (h (show 0 ≤ (1 : Fin 4) by decide)) (h (show 1 ≤ (2 : Fin 4) by decide))
    (h (show 2 ≤ (3 : Fin 4) by decide)) (ht _).1
  have hu' : phases (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)) = u ∘ σ := by
    funext i
    fin_cases i
    · exact he (σ 0)
    · exact he (σ 1)
    · exact he (σ 2)
    · exact he (σ 3)
  rw [hu'] at hr
  obtain ⟨a,b,c,d,hreg,hf,hcan⟩ := hr
  rw [sym.perm] at hf
  exact ⟨a,b,c,d,hreg,hf,fun e => target_of_perm (hcan e)⟩

/-! ## From a minimum to a curve -/

/-- Analytic input to the reduction. These are only required at minima on
the closed cube. The last four fields are Part II and Part III §§3–5. -/
structure Exclusions (F : Vec → ℝ) : Prop where
  three : ∀ u ∈ cube, IsMinOn F cube u → NoThree u
  pairs : ∀ u ∈ cube, IsMinOn F cube u → NoPairs u
  triple : ∀ x y : ℝ, 1/2 < x → x < 1 → -1 < y → y < x → ¬ IsMinOn F cube ![y,x,x,x]
  twoZero : ∀ t : ℝ, -1 < t → t < 1 → ¬ IsMinOn F cube ![t,t,1,1]
  axis : ∀ t : ℝ, 0 < t → t ≤ 1 → ¬ IsMinOn F cube ![t,t,t,t]
  positive : ∀ x : ℝ, 0 < x → x < 1 → ¬ IsMinOn F cube ![1,x,x,2*x^2-1]

/-- A representative attaining the same value, including the inverse
image information needed at both special points. -/
def CurveWitness (F : Vec → ℝ) (u : Vec) : Prop :=
  (∃ x ∈ Icc (1/2 : ℝ) 1, F u = F ![-1,x,x,x] ∧ (x = 1/2 → Target u)) ∨
  (∃ x ∈ Icc (-1 : ℝ) 0, F u = F ![1,x,x,2*x^2-1] ∧ (x = -1/2 → Target u)) ∨
  (∃ x ∈ Icc (0 : ℝ) 1, F u = F ![1,-1,x,-x])

private theorem transfer_min {F : Vec → ℝ} {u v : Vec} (h : IsMinOn F cube u)
    (he : F u = F v) : IsMinOn F cube v := by
  rw [isMinOn_iff] at h ⊢
  intro x hx
  rw [← he]
  exact h x hx

private theorem swap03 (F : Vec → ℝ) (sym : Symmetries F) (a b c d : ℝ) :
    F ![a,b,c,d] = F ![d,b,c,a] := by
  rw [← sym.perm ![a,b,c,d] (Equiv.swap 0 3)]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem swap13 (F : Vec → ℝ) (sym : Symmetries F) (a b c d : ℝ) :
    F ![a,b,c,d] = F ![a,d,c,b] := by
  rw [← sym.perm ![a,b,c,d] (Equiv.swap 1 3)]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem second_witness {F : Vec → ℝ} (sym : Symmetries F)
    {u : Vec} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/4))
    (hf : F u = F (phases (1/2) t t (1/2 - 2*t))) (htarg : t = 1/6 → Target u) :
    CurveWitness F u := by
  have hx := C_positive ht.1.le ht.2
  refine Or.inr (Or.inl ⟨-C t, ⟨neg_le_neg (C_mem t).2, neg_nonpos.mpr hx.le⟩, ?_, ?_⟩)
  · rw [hf, ← sym.neg, phases, C_half, C_compl, C_double]
    have : (-C t)^2 = C t ^ 2 := by ring
    rw [this]
    congr 1
    funext i
    fin_cases i
    · exact neg_neg _
    · rfl
    · rfl
    · exact neg_neg _
  · intro he
    apply htarg
    have he' : C t = C (1/6) := by rw [C_sixth]; linarith
    rcases lt_trichotomy t (1/6) with h | h | h
    · exact ((C_lt ht.1.le (by norm_num) h).ne he'.symm).elim
    · exact h
    · exact ((C_lt (by norm_num) (by linarith [ht.2]) h).ne he').elim

/-- The full minimizer classification, with no choice of chamber or
genericity assumptions left to the caller. -/
theorem minimizer {F : Vec → ℝ} (sym : Symmetries F) (ex : Exclusions F)
    {u : Vec} (hu : u ∈ cube) (hm : IsMinOn F cube u) : CurveWitness F u := by
  obtain ⟨a, b, c, d, hr, hf, htarg⟩ := reaches_chamber sym hu
  have hm' := transfer_min hm hf
  have hh := transfer_min hm' (sym.had a b c d).symm
  have hmem : hadamard a b c d ∈ cube := phases_mem _ _ _ _
  have br := classify hr (ex.three _ (phases_mem _ _ _ _) hm')
    (ex.three _ hmem hh) (ex.pairs _ hmem hh)
  induction br with
  | @first t ht =>
    have lo : 1/2 ≤ C t := by
      rcases ht.2.eq_or_lt with h | h
      · rw [h, C_sixth]
      · simpa only [C_sixth] using (C_lt ht.1 (by norm_num) h).le
    refine Or.inl ⟨C t, ⟨lo, (C_mem _).2⟩, by simpa only [phases, C_half] using hf, ?_⟩
    intro he
    have he' : t = 1/6 := ht.2.eq_of_not_lt fun k => by
      have h := C_lt ht.1 (by norm_num) k
      rw [he, C_sixth] at h
      exact lt_irrefl _ h
    exact htarg ⟨rfl, he', he', he'⟩
  | @secondLeft t ht =>
    apply second_witness sym ht hf
    intro e
    exact htarg ⟨rfl, e, e, by linarith⟩
  | @secondRight t ht =>
    refine second_witness sym ht (hf.trans (swap13 F sym _ _ _ _)) ?_
    intro e
    exact htarg ⟨rfl, by linarith, e, e⟩
  | @third t ht =>
    have lo : 0 ≤ C t := by
      rcases ht.2.eq_or_lt with h | h
      · rw [h, C_quarter]
      · exact (C_positive ht.1 h).le
    refine Or.inr (Or.inr ⟨C t, ⟨lo, (C_mem _).2⟩, ?_⟩)
    rw [hf, phases, C_half, C_compl, C_zero, swap03 F sym, swap13 F sym]
  | @triple a t ht hle ha =>
    have hai := C_interior (t := a) (by linarith) ha
    have hti := C_interior ht (by linarith)
    have hx := C_lt ht.le (show 1/6 ≤ (1/2:ℝ) by norm_num) (by linarith)
    rw [C_sixth] at hx
    exact (ex.triple _ _ hx hti.2 hai.1 (C_lt ht.le ha.le (by linarith)) hm').elim
  | @positive t ht =>
    have hti := C_interior ht.1 (by linarith [ht.2])
    rw [phases, C_double, C_zero, swap03 F sym] at hf
    exact (ex.positive _ (C_positive ht.1.le ht.2) hti.2 (transfer_min hm hf)).elim
  | @twoZero a ha =>
    have hai := C_interior ha.1 ha.2
    rw [phases, C_zero] at hm'
    exact (ex.twoZero _ hai.1 hai.2 hm').elim
  | @axis a ha =>
    have hx := C_positive (t := a/2) (by linarith [ha.1]) (by linarith [ha.2])
    simp only [hadamard, phases, add_zero, sub_zero] at hh
    exact (ex.axis _ hx (C_mem _).2 hh).elim

/-- Lower bounds on the three closed arcs of Part III (2). -/
structure CurveBounds (F : Vec → ℝ) (m : ℝ) : Prop where
  first : ∀ x ∈ Icc (1/2 : ℝ) 1, m ≤ F ![-1,x,x,x]
  second : ∀ x ∈ Icc (-1 : ℝ) 0, m ≤ F ![1,x,x,2*x^2-1]
  third : ∀ x ∈ Icc (0 : ℝ) 1, m ≤ F ![1,-1,x,-x]

structure CurveEquality (F : Vec → ℝ) (m : ℝ) : Prop where
  first : ∀ x ∈ Icc (1/2 : ℝ) 1, F ![-1,x,x,x] = m → x = 1/2
  second : ∀ x ∈ Icc (-1 : ℝ) 0, F ![1,x,x,2*x^2-1] = m → x = -1/2
  third : ∀ x ∈ Icc (0 : ℝ) 1, F ![1,-1,x,-x] ≠ m

theorem reduction {F : Vec → ℝ} {m : ℝ} (sym : Symmetries F) (ex : Exclusions F)
    (cont : ContinuousOn F cube) (bounds : CurveBounds F m) : ∀ u ∈ cube, m ≤ F u := by
  have hne : cube.Nonempty := ⟨_, phases_mem 0 0 0 0⟩
  have hcompact : IsCompact cube := isCompact_Icc
  obtain ⟨v, hv, hm⟩ := hcompact.exists_isMinOn hne cont
  intro u hu
  refine le_trans ?_ (isMinOn_iff.mp hm u hu)
  rcases minimizer sym ex hv hm with ⟨x,hx,hf,_⟩ | ⟨x,hx,hf,_⟩ | ⟨x,hx,hf⟩
  · exact (bounds.first x hx).trans_eq hf.symm
  · exact (bounds.second x hx).trans_eq hf.symm
  · exact (bounds.third x hx).trans_eq hf.symm

theorem reduction_eq {F : Vec → ℝ} {m : ℝ} (sym : Symmetries F) (ex : Exclusions F)
    (lower : ∀ u ∈ cube, m ≤ F u) (eq : CurveEquality F m)
    {u : Vec} (hu : u ∈ cube) (he : F u = m) : Target u := by
  have hm : IsMinOn F cube u := isMinOn_iff.mpr fun v hv => he.trans_le (lower v hv)
  rcases minimizer sym ex hu hm with ⟨x,hx,hf,ht⟩ | ⟨x,hx,hf,ht⟩ | ⟨x,hx,hf⟩
  · exact ht (eq.first x hx (hf.symm.trans he))
  · exact ht (eq.second x hx (hf.symm.trans he))
  · exact (eq.third x hx (hf.symm.trans he)).elim

/-! ## Part III §1. Algebra of the interior tests

Only three different positive parameters are needed in the Hessian test.
Clearing the three denominators gives a quadratic, so no identity theorem
for infinite products is needed in this step. For repeated pairs the strict
sum-of-squares inequality replaces the concavity argument.
-/

noncomputable section

def dFactor (r t : ℝ) : ℝ := r / (1 + r*t)

theorem factor_pos {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : -1 ≤ t) :
    0 < 1 + r*t := by
  nlinarith [hr.1, hr.2]

def kernelTerm (A A' x y r : ℝ) : ℝ :=
  A * dFactor r x * dFactor r y + A' * dFactor r (-x) * dFactor r (-y)

private theorem kernel_strict {A A' x y r : ℝ} (ha : 0 < A) (ha' : 0 ≤ A')
    (hr : r ∈ Ioo (0 : ℝ) 1) (hx : -1 < x) (hxy : x < y) :
    kernelTerm A A' x y r + kernelTerm A A' x y r <
      kernelTerm A A' x x r + kernelTerm A A' y y r := by
  have h : dFactor r y < dFactor r x :=
    div_lt_div_of_pos_left hr.1 (factor_pos hr hx.le)
      (add_lt_add_right (mul_lt_mul_of_pos_left hxy hr.1) _)
  have h₁ := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne))
  have h₂ := mul_nonneg ha' (sq_nonneg (dFactor r (-y) - dFactor r (-x)))
  unfold kernelTerm
  linarith only [h₁, h₂]

/-- Incompatible first and second variation conditions at two distinct
repeated interior values. Here mx and my stand for M(x,x) and M(y,y). -/
theorem pairs_impossible {A A' x y B mx my : ℝ} {r : ℕ → ℝ}
    (ha : 0 < A) (ha' : 0 ≤ A') (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hx : -1 < x) (hxy : x < y)
    (hB : HasSum (fun n => kernelTerm A A' x y (r n)) B)
    (hmx : HasSum (fun n => kernelTerm A A' x x (r n)) mx)
    (hmy : HasSum (fun n => kernelTerm A A' y y (r n)) my)
    (hxB : mx ≤ B) (hyB : my ≤ B) : False := by
  have hlt := fun n => kernel_strict ha ha' (hr n) hx hxy
  have h : B + B < mx + my := hasSum_lt (fun n => (hlt n).le) (hlt 0)
    (hB.add hB) (hmx.add hmy)
  exact h.not_ge (add_le_add hxB hyB)

private theorem quadratic_vanishes {a b c s t u : ℝ}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hs : a + b*s + c*s^2 = 0) (ht : a + b*t + c*t^2 = 0)
    (hu : a + b*u + c*u^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hab : b + c*(s+t) = 0 := by
    apply (mul_eq_zero.mp (show (s-t)*(b+c*(s+t)) = 0 by linear_combination hs - ht)).resolve_left
    exact sub_ne_zero.mpr hst
  have hab' : b + c*(s+u) = 0 := by
    apply (mul_eq_zero.mp (show (s-u)*(b+c*(s+u)) = 0 by linear_combination hs - hu)).resolve_left
    exact sub_ne_zero.mpr hsu
  have hc := (mul_eq_zero.mp (show (t-u)*c = 0 by
    linear_combination hab - hab')).resolve_left (sub_ne_zero.mpr htu)
  subst c
  simp only [zero_mul, add_zero] at hab
  subst b
  exact ⟨by simpa using hs, rfl, rfl⟩

abbrev Vec3 := Fin 3 → ℝ

def dRow (r x y z : ℝ) : Vec3 := ![dFactor r x, dFactor r y, dFactor r z]

/-- Three Cauchy rows separate the directions in the three selected
positions. The hypotheses on the remaining rows can be arbitrarily weak. -/
theorem dRow_separates {x y z : ℝ} {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hanti : StrictAnti r) (hx : -1 < x) (hxy : x < y) (hyz : y < z)
    {b : Vec3} (hb : b ≠ 0) : ∃ n, dRow (r n) x y z ⬝ᵥ b ≠ 0 := by
  by_contra! h
  have he (n : ℕ) :
      (b 0 + b 1 + b 2) + (b 0*(y+z) + b 1*(x+z) + b 2*(x+y))*r n +
        (b 0*y*z + b 1*x*z + b 2*x*y)*(r n)^2 = 0 := by
    have hn := h n
    simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, ← add_assoc] at hn
    change dFactor (r n) x * b 0 + dFactor (r n) y * b 1 +
      dFactor (r n) z * b 2 = 0 at hn
    have hx' := factor_pos (hr n) hx.le
    have hy' := factor_pos (hr n) (t := y) (by linarith)
    have hz' := factor_pos (hr n) (t := z) (by linarith)
    have hpos := (hr n).1
    unfold dFactor at hn
    field_simp at hn
    rw [mul_zero] at hn
    replace hn := (mul_eq_zero.mp hn).resolve_left hpos.ne'
    linear_combination hn
  obtain ⟨h₀, h₁, h₂⟩ := quadratic_vanishes
    (hanti.injective.ne (show 0 ≠ (1 : ℕ) by decide))
    (hanti.injective.ne (show 0 ≠ (2 : ℕ) by decide))
    (hanti.injective.ne (show 1 ≠ (2 : ℕ) by decide)) (he 0) (he 1) (he 2)
  have h₃ : b 0 = 0 := by
    apply (mul_eq_zero.mp (show b 0 * ((x-y)*(x-z)) = 0 by
      linear_combination x^2*h₀ - x*h₁ + h₂)).resolve_right
    exact mul_ne_zero (sub_ne_zero.mpr hxy.ne) (sub_ne_zero.mpr (hxy.trans hyz).ne)
  have h₄ : b 1 = 0 := by
    apply (mul_eq_zero.mp (show b 1 * ((y-x)*(y-z)) = 0 by
      linear_combination y^2*h₀ - y*h₁ + h₂)).resolve_right
    exact mul_ne_zero (sub_ne_zero.mpr hxy.ne') (sub_ne_zero.mpr hyz.ne)
  apply hb
  funext i
  fin_cases i
  · exact h₃
  · exact h₄
  · exact show b 2 = 0 by linarith

private theorem common_normal (D E : Vec3) :
    ∃ b : Vec3, b ≠ 0 ∧ D ⬝ᵥ b = 0 ∧ E ⬝ᵥ b = 0 := by
  let f := (dotProductEquiv ℝ (Fin 3) D).prod (dotProductEquiv ℝ (Fin 3) E)
  have hk : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_prod]
  obtain ⟨b,hb,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he := LinearMap.mem_ker.mp hb
  exact ⟨b, hne, congrArg Prod.fst he, congrArg Prod.snd he⟩

def hessianLoss (A A' x y z : ℝ) (b : Vec3) (r : ℝ) : ℝ :=
  A * (dRow r x y z ⬝ᵥ b)^2 + A' * (dRow r (-x) (-y) (-z) ⬝ᵥ b)^2

/-- Contradiction to positive semidefiniteness of the three-position
Hessian in §1. The two rank-one terms may even be linearly dependent. -/
theorem three_impossible {A A' x y z : ℝ} {r : ℕ → ℝ}
    (ha : 0 < A) (ha' : 0 ≤ A') (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hanti : StrictAnti r) (hx : -1 < x) (hxy : x < y) (hyz : y < z)
    (D E : Vec3)
    (hpsd : ∀ b : Vec3, ∃ loss : ℝ, HasSum (fun n => hessianLoss A A' x y z b (r n)) loss ∧
      loss ≤ A * (D ⬝ᵥ b)^2 + A' * (E ⬝ᵥ b)^2) : False := by
  obtain ⟨b,hb,hd,he⟩ := common_normal D E
  obtain ⟨n,hn⟩ := dRow_separates hr hanti hx hxy hyz hb
  obtain ⟨loss,hs,hl⟩ := hpsd b
  have hpos : 0 < hessianLoss A A' x y z b (r n) :=
    add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero hn)) (mul_nonneg ha' (sq_nonneg _))
  have hle := le_hasSum hs n fun _ _ =>
    add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg ha' (sq_nonneg _))
  simpa [hd, he] using (hpos.trans_le (hle.trans hl))


/-! ## Part III §5. Positive arc of the second curve -/

open Filter Topology

/-- Cancel one factor in a comparison of positive infinite products.
The finite inequalities are passed to the limit before making any
strict comparison. -/
theorem prod_cancel_le {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasProd f a) (hg : HasProd g b)
    (hf₀ : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n) (n : ℕ) :
    a * g n ≤ b * f n := by
  change Tendsto (fun s : Finset ℕ => ∏ i ∈ s, f i) atTop (𝓝 a) at hf
  change Tendsto (fun s : Finset ℕ => ∏ i ∈ s, g i) atTop (𝓝 b) at hg
  apply le_of_tendsto_of_tendsto (hf.mul_const (g n)) (hg.mul_const (f n))
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hs
  have hn : n ∈ s := hs (Finset.mem_singleton_self n)
  have hp := Finset.prod_le_prod₀ (s := s.erase n) (fun i _ => hf₀ i) (fun i _ => hle i)
  rw [← Finset.prod_erase_mul s f hn, ← Finset.prod_erase_mul s g hn, mul_right_comm _ (g n) (f n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (hf₀ n))
    ((hf₀ n).trans (hle n))

/-- Three factors which are canceled in the boundary derivative test. -/
def tri (r t x y : ℝ) : ℝ := (1+r*t)*(1+r*x)*(1+r*y)

def arcFactor (r t x y : ℝ) : ℝ := tri r t x y * (1+r*x)

private theorem tri_pos {r t x y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (ht : -1 ≤ t) (hx : -1 ≤ x) (hy : -1 ≤ y) : 0 < tri r t x y :=
  mul_pos (mul_pos (factor_pos hr ht) (factor_pos hr hx)) (factor_pos hr hy)

private theorem tri_le {r x y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    tri r (-1) (-x) (-y) ≤ tri r 1 x y := by
  have hx' : 1 + r*(-x) ≤ 1 + r*x := by nlinarith [hr.1, hx.1]
  have hxy : (1+r*(-1))*(1+r*(-y)) ≤ (1+r*1)*(1+r*y) := by
    nlinarith [hr.1, hy.1]
  unfold tri
  rw [mul_right_comm, mul_right_comm (1+r*1)]
  exact mul_le_mul hxy hx' (factor_pos hr (by linarith [hx.2])).le
    (mul_pos (factor_pos hr (by norm_num)) (factor_pos hr hy.1)).le

private theorem arc_strict {A A' x y : ℝ} {r : ℕ → ℝ}
    (ha : HasProd (fun n => arcFactor (r n) 1 x y) A)
    (ha' : HasProd (fun n => arcFactor (r n) (-1) (-x) (-y)) A') (hp : 0 < A')
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    A' * tri (r n) 1 x y < A * tri (r n) (-1) (-x) (-y) := by
  have hm : -1 ≤ -x := by linarith [hx.2]
  have hn : -1 ≤ -y := by linarith [hy.2]
  have ht (i : ℕ) := tri_pos (hr i) le_rfl hm hn
  have ht' (i : ℕ) := tri_pos (hr i) (t := 1) (x := x) (by norm_num)
    (by linarith [hx.1]) hy.1
  have he (i : ℕ) : 1 + r i * (-x) < 1 + r i * x := by nlinarith [hx.1, (hr i).1]
  have h := prod_cancel_le ha' ha
    (fun i => (mul_pos (ht i) (factor_pos (hr i) hm)).le)
    (fun i => mul_le_mul (tri_le (hr i) hx hy) (he i).le
      (factor_pos (hr i) hm).le (ht' i).le) n
  unfold arcFactor at h
  rw [← mul_assoc, ← mul_assoc A] at h
  exact lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left (he n) (mul_pos hp (ht' n))).trans_le h)
    (factor_pos (hr n) hm).le

private theorem dFactor_sub {r t x y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (ht : -1 ≤ t) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    dFactor r x * dFactor r y - dFactor r t * dFactor r x =
      (t-y)*r^3 / tri r t x y := by
  have ht' := factor_pos hr ht
  have hx' := factor_pos hr hx
  have hy' := factor_pos hr hy
  unfold dFactor tri
  field_simp
  ring

private theorem arc_kernel_lt {A A' x y r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1)
    (he : A' * tri r 1 x y < A * tri r (-1) (-x) (-y)) :
    kernelTerm A A' 1 x r < kernelTerm A A' x y r := by
  have hx₁ : -1 ≤ x := by linarith [hx.1]
  have hx₂ : -1 ≤ -x := by linarith [hx.2]
  have hy₂ : -1 ≤ -y := by linarith [hy.2]
  have hp := tri_pos hr (t := 1) (by norm_num) hx₁ hy.1.le
  have hn := tri_pos hr le_rfl hx₂ hy₂
  have h : A' / tri r (-1) (-x) (-y) < A / tri r 1 x y :=
    (div_lt_div_iff₀ hn hp).mpr he
  have hpos := mul_pos (mul_pos (sub_pos.mpr hy.2) (pow_pos hr.1 3)) (sub_pos.mpr h)
  have h₁ := dFactor_sub hr (t := 1) (by norm_num) hx₁ hy.1.le
  have h₂ := dFactor_sub hr le_rfl hx₂ hy₂
  rw [← sub_pos]
  convert hpos using 1
  unfold kernelTerm
  linear_combination A*h₁ + A'*h₂

/-- Part III §5, with exactly the product and sum representations of A,
A' and the two M values as analytic inputs. In fact y may be arbitrary
in the open interval. -/
theorem positive_arc_lt {A A' x y M₁ M₂ : ℝ} {r : ℕ → ℝ}
    (ha : HasProd (fun n => arcFactor (r n) 1 x y) A)
    (ha' : HasProd (fun n => arcFactor (r n) (-1) (-x) (-y)) A') (hp : 0 < A')
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1)
    (h₁ : HasSum (fun n => kernelTerm A A' 1 x (r n)) M₁)
    (h₂ : HasSum (fun n => kernelTerm A A' x y (r n)) M₂) : M₁ < M₂ := by
  have hlt := fun n => arc_kernel_lt (hr n) hx hy
    (arc_strict ha ha' hp hr hx ⟨hy.1.le, hy.2.le⟩ n)
  exact hasSum_lt (fun n => (hlt n).le) (hlt 0) h₁ h₂


private theorem derivative_nonneg {f : ℝ → ℝ} {v ε : ℝ} (hε : 0 < ε)
    (hd : HasDerivAt f v 0) (h : ∀ t, 0 < t → t < ε → f 0 ≤ f t) : 0 ≤ v := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with t ht ht'
  exact (slope_nonneg_iff_of_le (le_of_lt ht)).mpr (h t ht ht')

private theorem mem_cube {a b c d : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (hc : c ∈ Icc (-1 : ℝ) 1) (hd : d ∈ Icc (-1 : ℝ) 1) :
    ![a,b,c,d] ∈ cube := by
  constructor <;> intro i <;> fin_cases i
  · exact ha.1
  · exact hb.1
  · exact hc.1
  · exact hd.1
  · exact ha.2
  · exact hb.2
  · exact hc.2
  · exact hd.2

/-- Converts the strict comparison to the `positive` exclusion. It is
enough to differentiate along two one-sided feasible paths in the cube. -/
theorem positive_arc_excluded {F : Vec → ℝ} {x y B M₁ M₂ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y = 2*x^2 - 1) (hlt : M₁ < M₂)
    (h₁ : HasDerivAt (fun t => F ![1-t, x+t, x, y]) ((1-x)*(M₁-B)) 0)
    (h₂ : HasDerivAt (fun t => F ![1, x+t, x, y-t]) ((x-y)*(B-M₂)) 0) :
    ¬ IsMinOn F cube ![1,x,x,y] := by
  intro hm
  obtain ⟨hx₀, hx₁⟩ := hx
  have hy₀ : -1 < y := by nlinarith
  have hy₁ : y < x := by nlinarith [mul_pos hx₀ (sub_pos.mpr hx₁)]
  have hu : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hx₁.le⟩
  have h₃ := derivative_nonneg (sub_pos.mpr hx₁) h₁ (by
    intro t ht ht'
    rw [sub_zero, add_zero]
    exact isMinOn_iff.mp hm _ (mem_cube ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hu ⟨hy₀.le, by linarith⟩))
  have h₄ := derivative_nonneg (lt_min (sub_pos.mpr hx₁) (show 0 < y+1 by linarith)) h₂ (by
    intro t ht ht'
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
    rw [add_zero, sub_zero]
    exact isMinOn_iff.mp hm _ (mem_cube ⟨by norm_num, le_rfl⟩
      ⟨by linarith, by linarith⟩ hu ⟨by linarith, by linarith⟩))
  have hm₁ := nonneg_of_mul_nonneg_right h₃ (sub_pos.mpr hx₁)
  have hm₂ := nonneg_of_mul_nonneg_right h₄ (sub_pos.mpr hy₁)
  linarith


/-! ## Part III §3. Two zero angles

Compare J directly to its endpoint instead of differentiating J at its
zeros. For the first sum use the squared ratio at min(r₀, 1/2). This
keeps track of the sign change of the summands at r = 1/2. For the
subtracted sum use the ratio at -r₀, with strict improvement at -r₁.
-/

def jTerm (t r : ℝ) : ℝ := r * (1-2*r) / (1+r*t)^2

private def ratio (t r : ℝ) : ℝ := (1+r*t)^2 / (1+r)^2

private theorem signed_pos {r t : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1+r*t := by
  have h : |r| * |t| < 1 := by
    exact (mul_le_of_le_one_right (abs_nonneg r) (abs_lt.mpr ht).le).trans_lt (abs_lt.mpr hr)
  rw [← abs_mul] at h
  linarith [(abs_lt.mp h).1]

private theorem ratio_anti {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    StrictAntiOn (ratio t) (Ioo (-1 : ℝ) 1) := by
  intro r hr s hs hrs
  have hr' : 0 < 1+r := by linarith [hr.1]
  have hs' : 0 < 1+s := by linarith [hs.1]
  unfold ratio
  rw [← div_pow, ← div_pow]
  apply pow_lt_pow_left₀ _ (div_pos (signed_pos hs ht) hs').le (by decide)
  apply (div_lt_div_iff₀ hs' hr').mpr
  nlinarith [mul_pos (sub_pos.mpr hrs) (sub_pos.mpr ht.2)]

private theorem jTerm_scale {r t : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : ratio t r * jTerm t r = jTerm 1 r := by
  have h := signed_pos hr ht
  have h' : 0 < 1+r := by linarith [hr.1]
  unfold ratio jTerm
  rw [mul_one]
  field_simp

private theorem jTerm_compare {t r s : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hrs : r ≤ s) :
    ratio t (min s (1/2)) * jTerm t r ≤ jTerm 1 r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hm : min s (1/2) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_min (by linarith [hs.1]) (by norm_num), lt_of_le_of_lt (min_le_left _ _) hs.2⟩
  rw [← jTerm_scale hr' ht]
  rcases le_total r (1/2) with h | h
  · exact mul_le_mul_of_nonneg_right
      ((ratio_anti ht).antitoneOn hr' hm (le_min hrs h))
      (div_nonneg (mul_nonneg hr.1.le (by linarith)) (sq_nonneg _))
  · exact mul_le_mul_of_nonpos_right
      ((ratio_anti ht).antitoneOn hm hr' ((min_le_right _ _).trans h))
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.1.le
        (by linarith)) (sq_nonneg _))

private theorem jTerm_negative {t r : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) : jTerm t (-r) < 0 := by
  have h := signed_pos (r := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ ht
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr.1)
    (by linarith [hr.1])) (pow_pos h 2)

/-- Product times signed sum, with sign reversal encoded by using -r
for the second term. P, U, N, V stand for p(t)², p(1)², p(-t)², p(-1)². -/
theorem two_zero_J_neg {t P U N V G G₁ H H₁ : ℝ} {r : ℕ → ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1) (hanti : StrictAnti r)
    (hP : HasProd (fun n => (1+r n*t)^2) P) (hU : HasProd (fun n => (1+r n)^2) U)
    (hN : HasProd (fun n => (1+(-r n)*t)^2) N) (hV : HasProd (fun n => (1+(-r n))^2) V)
    (hp : 0 < P) (hu : 0 < U) (hn : 0 < N) (hv : 0 < V)
    (hG : HasSum (fun n => jTerm t (r n)) G) (hG₁ : HasSum (fun n => jTerm 1 (r n)) G₁)
    (hH : HasSum (fun n => jTerm t (-r n)) H) (hH₁ : HasSum (fun n => jTerm 1 (-r n)) H₁)
    (hend : U*U*G₁ + V*V*H₁ = 0) : P*U*G + N*V*H < 0 := by
  have hm (n : ℕ) : -r n ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [(hr n).2], by linarith [(hr n).1]⟩
  have hs : min (r 0) (1/2) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_min (by linarith [(hr 0).1]) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (hr 0).2⟩
  have hpr : P ≤ U * ratio t (min (r 0) (1/2)) := by
    have h0 : r 0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(hr 0).1], (hr 0).2⟩
    refine le_trans (b := U * ratio t (r 0)) ?_
      (mul_le_mul_of_nonneg_left ((ratio_anti ht).antitoneOn hs h0 (min_le_left _ _)) hu.le)
    rw [ratio, ← mul_div_assoc, le_div_iff₀ (pow_pos (show 0 < 1+r 0 by linarith [h0.1]) 2)]
    exact prod_cancel_le hP hU (fun _ => sq_nonneg _) (fun i =>
      pow_le_pow_left₀ (factor_pos (hr i) ht.1.le).le
        (by nlinarith [(hr i).1, ht.2]) _) 0
  have hnr : V * ratio t (-r 0) ≤ N := by
    rw [ratio, ← mul_div_assoc, div_le_iff₀ (pow_pos (show 0 < 1+ -r 0 by linarith [(hr 0).2]) 2)]
    exact prod_cancel_le hV hN (fun _ => sq_nonneg _) (fun i =>
      pow_le_pow_left₀ (by linarith [(hr i).2])
        (by nlinarith [(hr i).1, ht.2]) _) 0
  have hgs : ratio t (min (r 0) (1/2)) * G ≤ G₁ :=
    hasSum_le (fun n => jTerm_compare ht (hr n) (hr 0) (hanti.antitone (Nat.zero_le n)))
      (hG.mul_left _) hG₁
  have hhs : ratio t (-r 0) * H < H₁ := by
    refine hasSum_lt (i := 1) ?_ ?_ (hH.mul_left _) hH₁
    · intro i
      change ratio t (-r 0) * jTerm t (-r i) ≤ jTerm 1 (-r i)
      rw [← jTerm_scale (hm i) ht]
      exact mul_le_mul_of_nonpos_right
        ((ratio_anti ht).antitoneOn (hm 0) (hm i) (neg_le_neg (hanti.antitone (Nat.zero_le i))))
        (jTerm_negative ht (hr i)).le
    · rw [← jTerm_scale (hm 1) ht]
      exact mul_lt_mul_of_neg_right
        (ratio_anti ht (hm 0) (hm 1) (neg_lt_neg (hanti (by decide : 0 < 1))))
        (jTerm_negative ht (hr 1))
  have hneg : H < 0 := hasSum_lt (fun n => (jTerm_negative ht (hr n)).le)
    (jTerm_negative ht (hr 0)) hH hasSum_zero
  have hcomp : N*V*H < V*V*H₁ := calc
    N*V*H ≤ (V*ratio t (-r 0))*V*H :=
      mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hnr hv.le) hneg.le
    _ = V*V*(ratio t (-r 0)*H) := by ring
    _ < V*V*H₁ := mul_lt_mul_of_pos_left hhs (mul_pos hv hv)
  rcases le_total G 0 with h | h
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hu).le h)
      (mul_neg_of_pos_of_neg (mul_pos hn hv) hneg)
  have hgcomp : P*U*G ≤ U*U*G₁ := calc
    P*U*G ≤ (U*ratio t (min (r 0) (1/2)))*U*G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpr hu.le) h
    _ = U*U*(ratio t (min (r 0) (1/2))*G) := by ring
    _ ≤ U*U*G₁ := mul_le_mul_of_nonneg_left hgs (mul_pos hu hu).le
  exact (add_lt_add_of_le_of_lt hgcomp hcomp).trans_eq hend


private theorem deriv_eq_on_interval {f g : ℝ → ℝ} (he : ∀ x ∈ Icc (-1 : ℝ) 1, f x = g x)
    {x a b : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    a = b := by
  have hu := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) x hx
  exact (hf.hasDerivWithinAt.derivWithin hu).symm.trans
    ((hg.hasDerivWithinAt.congr_of_mem he hx).derivWithin hu)

private theorem deriv_double (s : ℝ) :
    HasDerivAt (fun t : ℝ => 2*t^2-1) (4*s) s := by
  convert (((hasDerivAt_id' s).pow 2).const_mul 2).sub_const 1 using 1
  ring

/-- The fourth-order identity in §3 follows by twice differentiating a
one-variable consequence of H. The equality is used only on [-1,1],
so both endpoint derivatives are justified by uniqueness on that interval.
Here d and e differentiate W(t,1,1,1) and W(t,t,t,t), respectively. -/
theorem endpoint_identity {W : Vec → ℝ} (sym : Symmetries W) {d e : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun u => W ![u,1,1,1]) (d t) t)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun u => W ![u,u,u,u]) (e t) t)
    {β γ : ℝ} (hβ : HasDerivAt d β 1) (hγ : HasDerivAt e (4*β + 12*γ) 1) :
    d 1 = 3 * (γ-β) := by
  have heq (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      W ![2*s^2-1,1,1,1] = W ![s,s,s,s] := by
    obtain ⟨t, _, rfl⟩ := exists_phase hs
    simpa only [hadamard, phases, add_zero, sub_zero, show 2*t/2 = t by ring,
      C_zero, C_double] using (sym.had (2*t) 0 0 0).symm
  have hde (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      d (2*s^2-1) * (4*s) = e s := by
    have hmem : 2*s^2-1 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]⟩
    exact deriv_eq_on_interval (f := fun s => W ![2*s^2-1,1,1,1])
      heq hs ((hd _ hmem).comp (h := fun t : ℝ => 2*t^2-1) s (deriv_double s)) (he s hs)
  have hβ' : HasDerivAt d β (2*(1:ℝ)^2-1) := by norm_num; exact hβ
  have hcomp := (hβ'.comp (h := fun t : ℝ => 2*t^2-1) 1 (deriv_double 1)).mul ((hasDerivAt_id' (1:ℝ)).const_mul 4)
  have h := deriv_eq_on_interval (f := fun s => d (2*s^2-1) * (4*s))
    hde ⟨by norm_num, le_rfl⟩ hcomp hγ
  norm_num [Function.comp_def] at h
  linarith


/-! ## Part III §4. Three zero angles -/

open Finset

private theorem even_step {p m s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (he : 2 ≤ p+m) (ho : 8*s ≤ p-m) :
    p+m+12*u^2+32*s*u ≤ p*(1+u)^4 + m*(1-u)^4 ∧
    8*(s+u) ≤ p*(1+u)^4 - m*(1-u)^4 := by
  have he₀ : 0 ≤ p+m := by linarith
  have ho₀ : 0 ≤ p-m := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 6*u^2 by positivity),
      mul_le_mul_of_nonneg_left ho (show 0 ≤ 4*u by positivity),
      mul_nonneg (pow_nonneg hu 4) he₀, mul_nonneg (pow_nonneg hu 3) ho₀]
  · linarith only [ho, mul_le_mul_of_nonneg_left he (show 0 ≤ 4*u by positivity),
      mul_nonneg (pow_nonneg hu 2) ho₀, mul_nonneg (pow_nonneg hu 3) he₀,
      mul_nonneg (pow_nonneg hu 4) ho₀]

private theorem even_finite {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) {t : ℝ} (ht : 0 ≤ t)
    (s : Finset ℕ) :
    let p := (∏ i ∈ s, (1+r i*t))^4
    let m := (∏ i ∈ s, (1-r i*t))^4
    let S := ∑ i ∈ s, r i
    let T := ∑ i ∈ s, (r i)^2
    2 ≤ p+m ∧ 8*(S*t) ≤ p-m ∧ 2 + (16*S^2-4*T)*t^2 ≤ p+m := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert n s hn ih =>
    dsimp only at ih ⊢
    simp only [prod_insert hn, sum_insert hn, mul_pow]
    have hs : 0 ≤ ∑ i ∈ s, r i := sum_nonneg fun i _ => hr i
    have hu := mul_nonneg (hr n) ht
    have hst := mul_nonneg hs ht
    have h := even_step hst hu ih.1 ih.2.1
    refine ⟨?_, ?_, ?_⟩
    · linarith only [ih.1, h.1, sq_nonneg (r n*t), mul_nonneg hst hu]
    · linarith only [h.2]
    · linarith only [ih.2.2, h.1]

/-- The quadratic lower bound on the whole equal-cosine branch. -/
theorem axis_lower {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) {t S T p m : ℝ} (ht : 0 ≤ t)
    (hs : HasSum r S) (hts : HasSum (fun n => (r n)^2) T)
    (hp : HasProd (fun n => 1+r n*t) p) (hm : HasProd (fun n => 1-r n*t) m) :
    2 + (16*S^2-4*T)*t^2 ≤ p^4+m^4 := by
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add ((((hs.tendsto_sum_nat.pow 2).const_mul 16).sub
      (hts.tendsto_sum_nat.const_mul 4)).mul_const (t^2)))
    ((hp.tendsto_prod_nat.pow 4).add (hm.tendsto_prod_nat.pow 4))
  exact Eventually.of_forall fun n => (even_finite hr ht (range n)).2.2

/-- The next-factor estimate for u = q^(2n-1), where 0 < u ≤ q. -/
theorem next_factor_bound {u q : ℝ} (hu : 0 < u) (huq : u ≤ q) (hq : q ≤ 1) :
    (2*u / (1+u^2))^3 ≤ 4 * (2*(u*q^2) / (1+(u*q^2)^2)) := by
  have hq₀ := hu.trans_le huq
  have h₁ : 1+(u*q^2)^2 ≤ (1+u^2)^3 := by
    have h₂ : u*q^2 ≤ u := mul_le_of_le_one_right hu.le (by nlinarith)
    have h₃ := pow_le_pow_left₀ (show 0 ≤ u*q^2 by positivity) h₂ 2
    linarith only [h₃, sq_nonneg u, pow_nonneg hu.le 4, pow_nonneg hu.le 6]
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huq 2) hu.le])
    (by positivity) h₁

/-- A product with increments bounded by r loses at most the sum of
all pair products relative to the linear approximation. -/
private theorem product_error {r f : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ i, |f i - 1| ≤ r i) (s : Finset ℕ) :
    let S := ∑ i ∈ s, r i
    let T := ∑ i ∈ s, (r i)^2
    let P := ∏ i ∈ s, f i
    T ≤ S^2 ∧ 1-S ≤ P ∧ 1 + (∑ i ∈ s, (f i - 1)) - (S^2-T)/2 ≤ P := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert n s hn ih =>
    dsimp only at ih ⊢
    simp only [prod_insert hn, sum_insert hn]
    let S := ∑ i ∈ s, r i
    let P := ∏ i ∈ s, f i
    have hs : 0 ≤ S := sum_nonneg fun i _ => (hr i).1.le
    have hfn := abs_le.mp (hf n)
    have hf₀ : 0 ≤ f n := by linarith [(hr n).2]
    have hp₀ : 0 ≤ P := prod_nonneg fun i _ => by
      linarith [(abs_le.mp (hf i)).1, (hr i).2]
    have hsum : (∑ i ∈ s, (f i - 1)) ≤ S := sum_le_sum fun i _ => (abs_le.mp (hf i)).2
    let L := min P (1+S)
    have hlo : 1-S ≤ L := le_min ih.2.1 (by linarith)
    have hhi : L ≤ 1+S := min_le_right _ _
    have herr : 1 + (∑ i ∈ s, (f i - 1)) - (S^2 - ∑ i ∈ s, (r i)^2)/2 ≤ L :=
      le_min ih.2.2 (by linarith [ih.1])
    have hcross : -(r n*S) ≤ (f n - 1)*(L-1) := by
      apply (abs_le.mp _).1
      rw [abs_mul]
      exact mul_le_mul (hf n) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (hr n).1.le
    have hns := mul_nonneg (hr n).1.le hs
    dsimp only [S, P] at herr hns hp₀ hcross
    refine ⟨?_, ?_, ?_⟩
    · linarith only [ih.1, hns]
    · have h₁ := mul_le_mul_of_nonneg_right (show 1-r n ≤ f n by linarith) hp₀
      have h₂ := mul_le_mul_of_nonneg_left ih.2.1 (sub_nonneg.mpr (hr n).2.le)
      linarith only [h₁, h₂, hns]
    · have h₃ := mul_le_mul_of_nonneg_left (show L ≤ P from min_le_left _ _) hf₀
      linarith only [herr, hcross, h₃]


def starU (r : ℝ) : ℝ := (1-r)*(1+r/2)^3
def starV (r : ℝ) : ℝ := (1+r)*(1-r/2)^3

private theorem starU_bound {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |starU r - 1| ≤ r := by
  unfold starU
  obtain ⟨h,h'⟩ := hr
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left
      (one_le_pow₀ (show 1 ≤ 1+r/2 by linarith) (n := 3)) (sub_nonneg.mpr h'.le)]
  · linarith only [h, sq_nonneg r, pow_nonneg h.le 3, pow_nonneg h.le 4]

private theorem starV_bound {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |starV r - 1| ≤ r := by
  unfold starV
  obtain ⟨h,h'⟩ := hr
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg h.le (sq_nonneg (2-2*r)), sq_nonneg r,
      mul_nonneg (pow_nonneg h.le 3) (sub_nonneg.mpr h'.le)]
  · have hpow : (1-r/2)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1+r by linarith)]

private theorem adjacent_le {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    2 * (∑ i ∈ range n, r i * r (i+1)) ≤
      (∑ i ∈ range (n+1), r i)^2 - ∑ i ∈ range (n+1), (r i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := single_le_sum (f := r) (fun i _ => (hr i).1.le) (mem_range.mpr (Nat.lt_succ_self n))
    rw [sum_range_succ (fun i => r i * r (i+1)) n, sum_range_succ r (n+1),
      sum_range_succ (fun i => (r i)^2) (n+1)]
    linarith only [ih, mul_le_mul_of_nonneg_right h (hr (n+1)).1.le]

private theorem star_finite {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ n, (r n)^3 ≤ 4*r (n+1)) (n : ℕ) :
    let S := ∑ i ∈ range n, r i
    let T := ∑ i ∈ range n, (r i)^2
    let S' := ∑ i ∈ range (n+1), r i
    let T' := ∑ i ∈ range (n+1), (r i)^2
    2 - 3/2*T - (S^2-T) - (S'^2-T')/2 ≤
      (∏ i ∈ range n, starU (r i)) + ∏ i ∈ range n, starV (r i) := by
  have hu := (product_error hr (fun i => starU_bound (hr i)) (range n)).2.2
  have hv := (product_error hr (fun i => starV_bound (hr i)) (range n)).2.2
  have h : (∑ i ∈ range n, (-(3/2)*(r i)^2 - r i*r (i+1))) ≤
      ∑ i ∈ range n, ((starU (r i)-1) + (starV (r i)-1)) := by
    refine sum_le_sum fun i _ => ?_
    unfold starU starV
    linarith only [mul_le_mul_of_nonneg_left (hc i) (hr i).1.le]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib] at h
  dsimp only
  linarith only [hu,hv,h,adjacent_le hr n]

/-- The target bound needed in §4. The finite estimates use a coarser
pair correction than the paper, which still gives a strict inequality. -/
theorem star_lower {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ n, (r n)^3 ≤ 4*r (n+1)) {S T U V : ℝ}
    (hs : HasSum r S) (ht : HasSum (fun n => (r n)^2) T)
    (hu : HasProd (fun n => starU (r n)) U) (hv : HasProd (fun n => starV (r n)) V) :
    2 - (4*S^2-T)/2 < U+V := by
  have hsn := hs.tendsto_sum_nat
  have htn := ht.tendsto_sum_nat
  have hd := (hsn.pow 2).sub htn
  have hd' := hd.comp (tendsto_add_atTop_nat 1)
  have hbound : 2 - 3/2*T - (S^2-T) - (S^2-T)/2 ≤ U+V := by
    apply le_of_tendsto_of_tendsto
      (((tendsto_const_nhds.sub (htn.const_mul (3/2))).sub hd).sub (hd'.div_const 2))
      (hu.tendsto_prod_nat.add hv.tendsto_prod_nat)
    exact Eventually.of_forall (star_finite hr hc)
  have hpair : 2*(r 0*r 1) ≤ S^2-T := by
    apply ge_of_tendsto hd'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => r i * r (i+1))
      (fun i _ => mul_nonneg (hr i).1.le (hr (i+1)).1.le)
      (mem_range.mpr (show 0 < n from hn))) (by norm_num : (0:ℝ) ≤ 2)).trans (adjacent_le hr n)
  linarith only [hbound,hpair,mul_pos (hr 0).1 (hr 1).1]

/-- Exclusion on the axis from the first curve's endpoint bound, the
target estimate and the even-coefficient estimate. -/
theorem axis_excluded {F : Vec → ℝ} {t B S T Wstar : ℝ} (ht : 0 < t)
    (hzero : F ![0,0,0,0] = 2) (hend : Wstar + B*(3/4) ≤ 2)
    (hstar : 2 - (4*S^2-T)/2 < Wstar)
    (hlower : 2 + (16*S^2-4*T)*t^2 ≤ F ![t,t,t,t] + B*(6*t^2)) :
    ¬ IsMinOn F cube ![t,t,t,t] := by
  have hslope : 6*B < 16*S^2-4*T := by linarith
  intro hm
  have hz : (0:ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h := isMinOn_iff.mp hm _ (mem_cube hz hz hz hz)
  rw [hzero] at h
  linarith only [hlower, h, mul_lt_mul_of_pos_right hslope (pow_pos ht 2)]


/-! ## Differential tests for the repeated coordinate -/

/-- Scalar second variation test in a form usable for restrictions to
lines, without continuity assumptions on the second derivative. -/
theorem second_nonneg {f g : ℝ → ℝ} {a : ℝ} (hm : IsLocalMin f 0)
    (hd : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt f (g s) s) (hdd : HasDerivAt g a 0) :
    0 ≤ a := by
  have hd₀ := hd.self_of_nhds
  have hg₀ := hm.hasDerivAt_eq_zero hd₀
  by_contra! ha
  have hlt := (hdd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const ha
  have hf : ∀ᶠ s in 𝓝 (0:ℝ), f 0 ≤ f s := hm
  have hall : ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt f (g s) s ∧ f 0 ≤ f s ∧ g s < 0 := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, hf.filter_mono nhdsWithin_le_nhds,
      hlt, self_mem_nhdsWithin] with s hds hfs hss hs
    refine ⟨hds, hfs, ?_⟩
    have hs' : 0 < s := hs
    rw [← hg₀]
    exact lt_of_not_ge fun h => hss.not_ge ((slope_nonneg_iff_of_le hs'.le).mpr h)
  obtain ⟨u, hu, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hd' (s : ℝ) (hs : s ∈ Icc 0 u) : HasDerivAt f (g s) s := by
    rcases hs.1.eq_or_lt with h | h
    · rwa [← h]
    · exact (he ⟨h, hs.2⟩).1
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f g hu
    (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd' s (Ioo_subset_Icc_self hs))
  have hc' : g c < 0 := (he ⟨hc.1, hc.2.le⟩).2.2
  rw [hce] at hc'
  exact hc'.not_ge (div_nonneg (sub_nonneg.mpr (he ⟨hu, le_rfl⟩).2.1)
    (sub_nonneg.mpr (le_of_lt hu)))

/-- Repeated-value test (3), from opposite variations in two positions. -/
theorem repeated_test {F : Vec → ℝ} {x y z M B : ℝ} {g : ℝ → ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hm : IsMinOn F cube ![x,x,y,z])
    (hd : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => F ![x+t,x-t,y,z]) (g s) s)
    (hdd : HasDerivAt g (2*(B-M)) 0) : M ≤ B := by
  have hlocal : IsLocalMin (fun t => F ![x+t,x-t,y,z]) 0 := by
    have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), x+t ∈ Ioo (-1 : ℝ) 1 :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
    have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), x-t ∈ Ioo (-1 : ℝ) 1 :=
      (continuous_const.sub continuous_id).continuousAt.eventually
        (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
    change ∀ᶠ t in 𝓝 (0:ℝ), F ![x+0,x-0,y,z] ≤ F ![x+t,x-t,y,z]
    filter_upwards [h₁, h₂] with t ht ht'
    rw [add_zero, sub_zero]
    exact isMinOn_iff.mp hm _ (mem_cube (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') hy hz)
  linarith only [second_nonneg hlocal hd hdd]

def gradTerm (A A' t r : ℝ) : ℝ :=
  A * dFactor r t - A' * dFactor r (-t)

/-- The series identity J = W₁ - (2+t)M(t,t), also valid at t = 1. -/
theorem j_identity {A A' t W₁ M G H : ℝ} {r : ℕ → ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hw : HasSum (fun n => gradTerm A A' t (r n)) W₁)
    (hm : HasSum (fun n => kernelTerm A A' t t (r n)) M)
    (hg : HasSum (fun n => jTerm t (r n)) G)
    (hh : HasSum (fun n => jTerm t (-r n)) H) :
    A*G + A'*H = W₁ - (2+t)*M := by
  apply ((hg.mul_left A).add (hh.mul_left A')).unique
  apply (hw.sub (hm.mul_left (2+t))).congr_fun
  intro n
  have hp := factor_pos (hr n) ht.1
  have hn := factor_pos (hr n) (t := -t) (by linarith [ht.2])
  have one (u : ℝ) (hu : 0 < 1+u*t) :
      jTerm t u = dFactor u t - (2+t)*(dFactor u t)^2 := by
    unfold jTerm dFactor
    field_simp
    ring
  have hneg : 0 < 1+(-r n)*t := by simpa only [neg_mul, mul_neg] using hn
  have hd : dFactor (-r n) t = -dFactor (r n) (-t) := by
    simp only [dFactor, neg_mul, mul_neg, neg_div]
  rw [one _ hp, one _ hneg, hd]
  unfold gradTerm kernelTerm
  ring

/-- Combining the two differential tests with J(t) < 0 gives the
`twoZero` exclusion for each interior t. -/
theorem two_zero_excluded {F : Vec → ℝ} {t W₁ B M : ℝ} {g : ℝ → ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hj : W₁ - (2+t)*M < 0)
    (hw : HasDerivAt (fun s => F ![s,t,1,1]) (W₁ - (2+t)*B) t)
    (hd : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun u => F ![t+u,t-u,1,1]) (g s) s)
    (hdd : HasDerivAt g (2*(B-M)) 0) : ¬ IsMinOn F cube ![t,t,1,1] := by
  intro hm
  have h₁ : (1:ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have htest := repeated_test ht h₁ h₁ hm hd hdd
  have hmin : IsMinOn (fun s => F ![s,t,1,1]) (Icc (-1) 1) t :=
    isMinOn_iff.mpr fun s hs => isMinOn_iff.mp hm _ (mem_cube hs (Ioo_subset_Icc_self ht) h₁ h₁)
  have he := (hmin.isLocalMin (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero hw
  linarith only [he,hj,mul_le_mul_of_nonneg_left htest (show 0 ≤ 2+t by linarith [ht.1])]


/-- Difference of first derivatives in two coordinates for the same
fixed products. This identity includes the endpoint used in §5. -/
theorem gradient_sub {A A' x y Wx Wy M : ℝ} {r : ℕ → ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hwx : HasSum (fun n => gradTerm A A' x (r n)) Wx)
    (hwy : HasSum (fun n => gradTerm A A' y (r n)) Wy)
    (hm : HasSum (fun n => kernelTerm A A' x y (r n)) M) :
    Wx - Wy = (y-x)*M := by
  have hd (r x y : ℝ) (hp : 0 < 1+r*x) (hq : 0 < 1+r*y) :
      dFactor r x - dFactor r y = (y-x)*dFactor r x*dFactor r y := by
    unfold dFactor
    field_simp
    ring
  apply (hwx.sub hwy).unique
  apply (hm.mul_left (y-x)).congr_fun
  intro n
  have h₁ := hd (r n) x y (factor_pos (hr n) hx.1) (factor_pos (hr n) hy.1)
  have h₂ := hd (r n) (-x) (-y) (factor_pos (hr n) (by linarith [hx.2]))
    (factor_pos (hr n) (by linarith [hy.2]))
  unfold gradTerm kernelTerm
  linear_combination A*h₁ - A'*h₂

/-- The stationarity equations at distinct interior values force B = M. -/
theorem kernel_of_stationary {Wx Wy x y B S M : ℝ} (hxy : x ≠ y)
    (hm : Wx - Wy = (y-x)*M)
    (hx : Wx + B*x - B*S = 0) (hy : Wy + B*y - B*S = 0) : B = M := by
  have h : (x-y)*(B-M) = 0 := by linear_combination hx - hy - hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy))

end

end Torus.Chamber

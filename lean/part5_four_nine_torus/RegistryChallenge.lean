-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Gaussian energy on the four-dimensional checkerboard torus

Theorems 1–3 and the proposition of Part V.5. Only Theorem 3 takes prior
results as parameters. The three hypotheses are stated in full below.
-/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory ComplexConjugate
open scoped Real ENNReal

/-! A torus point is a tuple of unit phases modulo simultaneous negation.
Choose the first phase with positive real part, including the positive
imaginary unit as the boundary case. -/
abbrev I4 := Fin 4
abbrev Phases := I4 → ℂ

def Upper (z : ℂ) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)

abbrev Point := {z : Phases // (∀ i, ‖z i‖ = 1) ∧ Upper (z 0)}

def project (z : Phases) (h : ∀ i, ‖z i‖ = 1) : Point := by
  classical
  exact if hu : Upper (z 0) then ⟨z, h, hu⟩ else
    ⟨-z, fun i => by simp [h], by
      simp only [Pi.neg_apply, Upper, Complex.neg_re, Complex.neg_im] at *
      rcases lt_trichotomy (z 0).re 0 with hlt|heq|hgt
      · exact .inl (neg_pos.mpr hlt)
      · exact .inr ⟨by simp [heq], neg_nonneg.mpr (le_of_not_ge
          (fun hn => hu (.inr ⟨heq, hn⟩)))⟩
      · exact (hu (.inl hgt)).elim⟩

def rel (a x : Point) (i : I4) : ℂ := x.val i * conj (a.val i)
def C (a : Point) (i : I4) (x : Point) : ℝ := (rel a x i).re

def phase (b : Bool) (z : ℂ) := if b then conj z else z

/-- The frequencies of norm squared 2 are ±eᵢ ±eⱼ. Those of norm squared
4 are ±2eᵢ and the sixteen sign vectors. The negative double frequencies
are conjugates of the four displayed ones. -/
structure Quadrature (μ : Measure Point) : Prop where
  double (i : I4) : (∫ x, (x.val i)^2 ∂μ) = 0
  pair (i j : I4) (hne : i ≠ j) (s t : Bool) :
    (∫ x, phase s (x.val i) * phase t (x.val j) ∂μ) = 0
  signs (s : I4 → Bool) : (∫ x, ∏ i, phase (s i) (x.val i) ∂μ) = 0

/-! The eight signed codes and their uniform laws. -/
namespace Weights
abbrev Variant := Fin 2 × Fin 2 × Fin 2

def ternarySign (a : Fin 2) : ZMod 3 := if a = 0 then 1 else -1

/-- The signed version of the paper's ternary parametrization. -/
def codeword (v : Variant) (s t : ZMod 3) : Fin 4 → ZMod 3 :=
  ![s, ternarySign v.1 * t, ternarySign v.2.1 * (s + t), ternarySign v.2.2 * (s - t)]
end Weights
open Weights

def root (u : ZMod 3) : ℂ :=
  if u = 0 then 1 else ⟨-1 / 2, (Real.sqrt 3 / 2) * (if u = 1 then 1 else -1)⟩

@[simp] theorem root_norm (u : ZMod 3) : ‖root u‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  unfold root
  split_ifs <;> norm_num [div_pow, Real.sq_sqrt]

abbrev Word := I4 → ZMod 3

def ternary (a : Point) (u : Word) : Point :=
  project (fun i => a.val i * root (u i)) (fun i => by simp [a.property.1])

abbrev Grid := ZMod 3 × ZMod 3
def code (a : Point) (v : Variant) (t : Grid) := ternary a (codeword v t.1 t.2)
def IsNineTranslate (x : Fin 9 → Point) : Prop :=
  ∃ a v, Set.range x = Set.range (code a v)

/-- A uniform law on a translate of a signed ternary subgroup, evaluated on f. -/
def codeAvg (a : Point) (v : Variant) (f : Point → ℝ) :=
  ∑ s : ZMod 3, ∑ t : ZMod 3, (1 / 9 : ℝ) * f (ternary a (codeword v s t))

def Mixture (μ : Measure Point) (a : Point) : Prop :=
  ∃ p : Variant → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
    ∀ f : Point → ℝ, (∫ x, f x ∂μ) = ∑ v, p v * codeAvg a v f

/-- Uniform measure on the translate by `a` of the signed ternary subgroup `v`. -/
def codeLaw (a : Point) (v : Variant) : Measure Point :=
  ∑ p : ZMod 3 × ZMod 3, (1 / 9 : ℝ≥0∞) • Measure.dirac (ternary a (codeword v p.1 p.2))

def IsUniformNine (μ : Measure Point) := ∃ a v, μ = codeLaw a v

/-- The four sign vectors representing the subgroup. In a nonidentity row
the two coordinates other than 0 and k are shifted by half a period. -/
def fourSign (k i : I4) : ℝ := if k = 0 ∨ i = 0 ∨ i = k then 1 else -1

/-- Translate a by the kth subgroup element. The first phase is unchanged,
so these are already representatives in the chosen section of the quotient. -/
def fourTranslate (a : Point) (k : I4) : Point :=
  ⟨fun i ↦ (fourSign k i : ℂ) * a.val i, by
    constructor
    · intro i
      rw [norm_mul, a.property.1 i, mul_one]
      unfold fourSign
      split <;> simp
    · simpa [fourSign] using a.property.2⟩

/-- A list is a translate of the four classes in arbitrary order. -/
def IsFourTranslate (x : I4 → Point) : Prop :=
  ∃ a : Point, ∃ σ : Equiv.Perm I4, ∀ i, x i = fourTranslate a (σ i)

/-! The periodized Gaussian and its normalized theta product. -/
namespace Theta
def r (q : ℝ) (n : ℕ) : ℝ := 2 * q ^ (2 * n + 1) / (1 + q ^ (4 * n + 2))

/-- The constant in the Fourier series to product identity. -/
def normalization (q : ℝ) : ℝ :=
  (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) * ∏' n : ℕ, (1 + q ^ (4 * n + 2))

def gaussianFactor (b : ℝ) : ℝ := Real.sqrt (π / b) * normalization (Real.exp (-π ^ 2 / b))
end Theta

def p (q c : ℝ) : ℝ := ∏' n : ℕ, (1 + Theta.r q n * c)

def W (q : ℝ) (c : I4 → ℝ) : ℝ :=
  (∏ i, p q (c i)) + (∏ i, p q (-c i))

/-- Reciprocal checkerboard Gaussian evaluated at the difference of two points. -/
def V (b : ℝ) (x y : Point) : ℝ :=
  (∑' j : I4 → ℤ, Real.exp (-b * ∑ i, ((rel y x i).arg / (2 * π) + j i) ^ 2)) +
  (∑' j : I4 → ℤ, Real.exp (-b * ∑ i, ((rel y x i).arg / (2 * π) + 1 / 2 + j i) ^ 2))

/-- Ordered off-diagonal energy, counting repeated occurrences separately. -/
def ordered (m : ℕ) (b : ℝ) (x : Fin m → Point) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, V b (x i) (x j)

def kernel (q : ℝ) (z : Point × Point) := W q (fun i => C z.2 i z.1)
def target (q : ℝ) := W q ![1, -1/2, -1/2, -1/2]
def selfValue (q : ℝ) := W q (fun _ => 1)
def level (q : ℝ) := (selfValue q + 8 * target q) / 9
def energy (q : ℝ) (μ : Measure Point) := ∫ z, kernel q z ∂μ.prod μ
def collision (μ : Measure Point) := (μ.prod μ).real (Set.diagonal Point)
def excess (q : ℝ) (μ : Measure Point) := energy q μ - level q

def gaussianEnergy (b : ℝ) (μ : Measure Point) := ∫ z, V b z.1 z.2 ∂μ.prod μ
def ninePairValue (b : ℝ) :=
  Theta.gaussianFactor b ^ 4 * target (Real.exp (-π ^ 2 / b))

/-- Theorem 1 includes lists of nine and four points and probability laws
with collision probability at least 1/9, even those with a diffuse part.
The measure energy includes the diagonal. -/
def Theorem1 : Prop := ∀ b : ℝ, 0 < b →
    (∀ x : Fin 9 → Point, 72 * ninePairValue b ≤ ordered 9 b x ∧
      (ordered 9 b x = 72 * ninePairValue b ↔ IsNineTranslate x) ∧
      ((∀ y : Fin 9 → Point, ordered 9 b x ≤ ordered 9 b y) ↔ IsNineTranslate x)) ∧
    (∀ μ : Measure Point, IsProbabilityMeasure μ → 1/9 ≤ collision μ →
      ((∀ ν : Measure Point, IsProbabilityMeasure ν → 1/9 ≤ collision ν →
        gaussianEnergy b μ ≤ gaussianEnergy b ν) ↔ IsUniformNine μ)) ∧
    (∀ x : Fin 4 → Point, (∀ y, ordered 4 b x ≤ ordered 4 b y) ↔ IsFourTranslate x)

/-! Flat distance and quantitative stability. -/
namespace Flat

abbrev Vec := I4 → ℝ

def turn (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)

def phases (a : Vec) : Phases := fun i => turn (a i)

/-- All real displacements taking `y` to `x` modulo simultaneous negation. -/
def displacements (x y : Point) : Set Vec :=
  {d | phases d * y.val = x.val ∨ phases d * y.val = -x.val}

def euclid (d : Vec) : ℝ := √(∑ i, d i ^ 2)
end Flat
open Flat

/-- Euclidean quotient distance on the torus of Section V. -/
def flat (x y : Point) : ℝ := sInf (euclid '' displacements x y)

/-- Nine distinct positive-mass atoms with a bijective matching to a
translated signed code. The last inequality controls all remaining mass. -/
def Matches (μ : Measure Point) (δ K : ℝ) : Prop :=
  ∃ (x : Fin 9 → Point) (a : Point) (v : Weights.Variant) (e : Fin 9 ≃ Grid),
    Function.Injective x ∧ (∀ i, 0 < μ.real {x i}) ∧
    (∀ i, flat (x i) (code a v (e i)) ≤ K * Real.sqrt δ ∧
      |μ.real {x i} - 1/9| ≤ K * Real.sqrt δ) ∧
    1 - (∑ i, μ.real {x i}) ≤ K * δ

/-- The proposition in Part V.5 with constants uniform on compact sets of nomes. -/
def Proposition : Prop :=
  (∀ q : ℝ, 0 < q → q < 1 → ∀ μ : Measure Point, IsProbabilityMeasure μ →
    1/9 ≤ collision μ → 0 ≤ excess q μ ∧ (excess q μ = 0 ↔ IsUniformNine μ)) ∧
  ∀ J : Set ℝ, IsCompact J → J ⊆ Set.Ioo 0 1 →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ q ∈ J, ∀ μ : Measure Point, IsProbabilityMeasure μ →
      1/9 ≤ collision μ → excess q μ ≤ ε → Matches μ (excess q μ) K

/-! Euclidean configurations, their energies and the inputs to Theorem 3. -/
namespace Transfer
open Filter
open scoped Topology FourierTransform

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Operator := V →L[ℝ] V
abbrev Rotation := V ≃ₗᵢ[ℝ] V
abbrev Rate := Set.Ioi (0 : ℝ)
abbrev IntVec := Fin 4 → ℤ

def embed (z : IntVec) : V := WithLp.toLp 2 fun i => (z i : ℝ)

abbrev Checker := {z : IntVec // Even (∑ i, z i)}
def checkerPoint (v : Checker) := embed v.val

/-- Twice each coordinate is integral and all fractional parts coincide. -/
def reciprocal : AddSubgroup V where
  carrier := {x | (∀ i, ∃ n : ℤ, 2 * x i = n) ∧ (∀ i, ∃ n : ℤ, x i - x 0 = n)}
  zero_mem' := by constructor <;> intro i <;> exact ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor
    · intro i
      obtain ⟨n, hn⟩ := hx i
      obtain ⟨m, hm⟩ := hy i
      exact ⟨n + m, by simp only [PiLp.add_apply, Int.cast_add]; linarith⟩
    · intro i
      obtain ⟨n, hn⟩ := hx' i
      obtain ⟨m, hm⟩ := hy' i
      exact ⟨n + m, by simp only [PiLp.add_apply, Int.cast_add]; linarith⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    constructor
    · intro i
      obtain ⟨n, hn⟩ := hx i
      exact ⟨-n, by simp only [PiLp.neg_apply, Int.cast_neg]; linarith⟩
    · intro i
      obtain ⟨n, hn⟩ := hx' i
      exact ⟨-n, by simp only [PiLp.neg_apply, Int.cast_neg]; linarith⟩

abbrev Period := ↥reciprocal

def Valid (m : ℕ) := m = 9 ∨ m = 4
def scale (m : ℕ) : ℝ := if m = 9 then Real.sqrt 6 else 2
def gamma (m : ℕ) (z : Period) : V := scale m • z.val
abbrev Label (m : ℕ) := Fin m × Period

/-- A family of occurrences. Local finiteness is stated separately where needed. -/
structure Cloud where
  Index : Type
  [countable : Countable Index]
  pt : Index → V

def orthogonal : Set Operator :=
  Set.range fun Q : Rotation => Q.toLinearIsometry.toContinuousLinearMap

/-- The distance on continuous linear maps is induced by the operator norm. -/
def Admissible (m : ℕ) (ε : ℝ) (X : Cloud) : Prop :=
  ∃ (F : Operator) (p : Fin m → V) (u : Label m → V) (e : Label m ≃ X.Index),
    |LinearMap.det F.toLinearMap| = 1 ∧ Metric.infDist F orthogonal ≤ ε ∧
    (∀ l, ‖u l‖ ≤ ε) ∧
    ∀ l, X.pt (e l) = F (p l.1 + gamma m l.2) + u l

/-- The bijection with the entire product records multiplicities in each cell. -/
def Periodic (X : Cloud) : Prop :=
  ∃ (Λ : Submodule ℤ V) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
    (k : ℕ) (p : Fin k → V) (e : (Fin k × ↥Λ) ≃ X.Index),
    ∀ l, X.pt (e l) = p l.1 + l.2.val

def Congruent (X : Cloud) : Prop :=
  ∃ (Q : Rotation) (t : V) (e : Checker ≃ X.Index),
    ∀ z, X.pt (e z) = t + Q (checkerPoint z)

def Inside (X : Cloud) (s : ℝ) := {i : X.Index // ‖X.pt i‖ < s}

def population (X : Cloud) (s : ℝ) : ℝ≥0∞ := ∑' _ : Inside X s, (1 : ℝ≥0∞)
abbrev Kernel := V → ℝ≥0∞

def gaussian (a : Rate) (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a.val * ‖v‖ ^ 2))

def mixture (μ : Measure Rate) (v : V) : ℝ≥0∞ := ∫⁻ a, gaussian a v ∂μ

def latticeEnergy (K : Kernel) : ℝ≥0∞ :=
  ∑' z : {z : Checker // z.val ≠ 0}, K (checkerPoint z.val)

/-- Ordered pairs of distinct occurrences, including coincident ones. -/
def pairSum (X : Cloud) (s : ℝ) (K : Kernel) : ℝ≥0∞ :=
  ∑' i : Inside X s, ∑' j : {j : Inside X s // j ≠ i},
    K (X.pt i.val - X.pt j.val.val)

def ballMean (X : Cloud) (s : ℝ) (K : Kernel) : ℝ≥0∞ :=
  pairSum X s K / population X s

def energy (X : Cloud) (K : Kernel) : ℝ≥0∞ :=
  liminf (fun s : ℝ => ballMean X s K) atTop

def Comparison (X : Cloud) (a : Rate) : Prop :=
  latticeEnergy (gaussian a) ≤ energy X (gaussian a) ∧
  (Periodic X → energy X (gaussian a) = latticeEnergy (gaussian a) → Congruent X)

def MixtureComparison (X : Cloud) (μ : Measure Rate) : Prop :=
  latticeEnergy (mixture μ) ≤ energy X (mixture μ) ∧
  (Periodic X → μ ≠ 0 → latticeEnergy (mixture μ) ≠ ∞ →
    energy X (mixture μ) = latticeEnergy (mixture μ) → Congruent X)

/-- Theorem 3. In both prescribed period shapes the shifts are arbitrary.
The absolute determinant is one. One tolerance bounds the distance to the
orthogonal group and each displacement for all positive rates and nonnegative
mixtures. See Comparison and MixtureComparison for the rigidity conditions. -/
def Theorem3 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ m, Valid m → ∀ X, Admissible m ε X →
    (∀ a, Comparison X a) ∧ ∀ μ, MixtureComparison X μ

def LocallyFinite (X : Cloud) : Prop := ∀ s, Finite (Inside X s)

def density (X : Cloud) (s : ℝ) : ℝ≥0∞ :=
  population X s / volume (Metric.ball (0 : V) s)

def HalfDensity (X : Cloud) : Prop :=
  LocallyFinite X ∧ Tendsto (density X) atTop (𝓝 (1 / 2))

def TranslationBounded (X : Cloud) : Prop :=
  ∃ N : ℕ, ∀ v : V, (∑' _ : {i : X.Index // ‖X.pt i - v‖ < 1}, (1 : ℝ≥0∞)) ≤ N

/-- Testing counting measures against continuous compactly supported functions. -/
def VagueLimit (X : ℕ → Cloud) (t : ℕ → V) (Y : Cloud) : Prop :=
  ∀ f : V → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i, f ((X n).pt i + t n)) atTop (𝓝 (∑' i, f (Y.pt i)))

/-- The distributional identity on the open unit ball, in cycles.
Mathlib's real Fourier transform has the negative sign and factor 2π. -/
def UnitGap (Y : Cloud) : Prop :=
  ∀ φ : V → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : V) 1 →
    HasSum (fun i => (𝓕 φ) (Y.pt i)) (φ 0 / 2)

def GapRigidity (C : ℕ → Cloud → Prop) : Prop :=
  ∀ (j : ℕ → ℕ) (X : ℕ → Cloud) (t : ℕ → V) (Y : Cloud), Tendsto j atTop atTop →
    (∀ n, C (j n) (X n)) → TranslationBounded Y → VagueLimit X t Y → UnitGap Y →
    Congruent Y

/-- G, Theorem 2. The cutoff is independent of the index and competitor. -/
def GTheorem2 : Prop :=
  ∀ C : ℕ → Cloud → Prop, (∀ j X, C j X → HalfDensity X) → GapRigidity C →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ X, C j X →
      ∀ a : Rate, a.val < δ → Comparison X a

/-- Four-dimensional kissing bound for points on the unit sphere. -/
def KissingBound : Prop :=
  ∀ S : Finset V, (∀ x ∈ S, ‖x‖ = 1) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x - y‖) → S.card ≤ 24

/-- Every allowed neighbor is at distance strictly above √2 − η and at least
24 distinct allowed neighbors are at distance strictly below √2 + η.
The allowed labels can be restricted to a finite sample. -/
def RegularAt (X : Cloud) (η : ℝ) (allowed : X.Index → Prop) (i : X.Index) : Prop :=
  (∀ j, allowed j → j ≠ i → Real.sqrt 2 - η < ‖X.pt i - X.pt j‖) ∧
  ∃ f : Fin 24 ↪ X.Index, ∀ k,
    allowed (f k) ∧ f k ≠ i ∧ ‖X.pt i - X.pt (f k)‖ < Real.sqrt 2 + η

def Regular (X : Cloud) (η : ℝ) : Prop := ∀ i, RegularAt X η (fun _ => True) i

def goodFraction (X : Cloud) (s η : ℝ) : ℝ≥0∞ :=
  (∑' _ : {i : Inside X s // RegularAt X η (fun j => ‖X.pt j‖ < s) i.val},
    (1 : ℝ≥0∞)) / population X s

/-- A sample consists of just the labels in the indicated ball.
Arbitrary finite sets in those balls are permitted. -/
def LocalTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∀ (X : ℕ → Cloud) (s : ℕ → ℝ), Tendsto s atTop atTop →
      (∀ n, Finite (Inside (X n) (s n))) →
      (∀ n, Function.Injective (fun i : Inside (X n) (s n) => (X n).pt i.val)) →
      1 / 2 ≤ liminf (fun n => density (X n) (s n)) atTop →
      Tendsto (fun n => goodFraction (X n) (s n) η) atTop (𝓝 1) →
      ∀ a : Rate, latticeEnergy (gaussian a) ≤
        liminf (fun n => ballMean (X n) (s n) (gaussian a)) atTop) ∧
    (∀ X, HalfDensity X → Function.Injective X.pt → Periodic X → Regular X η →
      ∀ a : Rate, energy X (gaussian a) = latticeEnergy (gaussian a) → Congruent X)

end Transfer

/-- Theorem 1. For every positive Gaussian rate, characterize the minimizers
among lists of nine or four occurrences and among probability laws with
collision probability at least 1/9, including laws with a diffuse part.
The lists count ordered pairs of distinct labels. The laws include the diagonal. -/
theorem theorem1 : Theorem1 := by sorry

/-- Theorem 2. A probability law annihilating both shells has atom mass
at most 1/9. Equality at a gives a mixture of the signed codes through a. -/
theorem theorem2 (μ : Measure Point) [IsProbabilityMeasure μ] (h : Quadrature μ) (a : Point) :
    μ.real {a} ≤ 1 / 9 ∧ (μ.real {a} = 1 / 9 → Mixture μ a) := by sorry

/-- Theorem 3. Assume G Theorem 2, the local theorem and the kissing bound.
Take nine translates of √6 times the reciprocal lattice or four translates
of twice that lattice, with arbitrary shifts. One ε > 0 works for all linear
maps F with |det F| = 1 and operator norm distance to O(4) at most ε, and
all displacements of individual occurrences of norm at most ε, even nonperiodic
ones. The checkerboard bounds the energy below for every positive Gaussian
rate and every nonnegative mixture. For a periodic configuration, equality
forces congruence to the checkerboard for a Gaussian, and also for a nonzero
mixture of finite lattice energy. -/
theorem theorem3 (G : Transfer.GTheorem2) (L : Transfer.LocalTheorem)
    (K : Transfer.KissingBound) : Transfer.Theorem3 := by sorry

/-- Part V.5. For probability laws with collision probability at least 1/9,
the normalized energy
excess is nonnegative, with rigidity at zero and quantitative matching for
small excess uniformly on compact sets of nomes in (0,1). -/
theorem proposition : Proposition := by sorry

end Torus

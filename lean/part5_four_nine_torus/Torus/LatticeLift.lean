-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Transfer
public import Torus.Empirical
public import Torus.FourPoint

/-!
# Orthogonal lifts of the two minimizing lists

The integer matrix below has orthogonal columns of squared length six.
Its transpose takes the period lattice into the checkerboard, and the
remaining classes are parametrized by the ternary code.
-/
@[expose] public section
noncomputable section
namespace Torus.Transfer

open Weights

def cols (x : V) : V := WithLp.toLp 2 ![
  2*x 0+x 2+x 3, 2*x 1+x 2-x 3, -x 0-x 1+2*x 2, -x 0+x 1+2*x 3]

def sixIso : V →ₗᵢ[ℝ] V where
  toFun x := (Real.sqrt 6)⁻¹ • cols x
  map_add' x y := by
    rw [← smul_add]
    congr 1
    ext i
    fin_cases i <;> simp [cols] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [cols] <;> ring
  norm_map' x := by
    have he : ‖cols x‖ ^ 2 = 6 * ‖x‖ ^ 2 := by
      simp [cols, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      ring
    change ‖(Real.sqrt 6)⁻¹ • cols x‖ = ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (Real.sqrt 6)⁻¹)]
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, he, inv_pow, Real.sq_sqrt (by norm_num)]
    ring

def ontoIso (I : V →ₗᵢ[ℝ] V) : Rotation :=
  LinearIsometryEquiv.ofSurjective I
    ((LinearMap.injective_iff_surjective (f := I.toLinearMap)).mp I.injective)

def six : Rotation := ontoIso sixIso

def gridVec (s t : ℤ) : V :=
  WithLp.toLp 2 ![(s : ℝ)/3, (t : ℝ)/3, ((s:ℝ)+t)/3, ((s:ℝ)-t)/3]

theorem six_apply (x : V) : six x = (Real.sqrt 6)⁻¹ • cols x := rfl

theorem six_scalar (x y : V) (h : cols x = (6 : ℝ) • y) : six x = scale 9 • y := by
  rw [six_apply, h, smul_smul]
  have h6 : (Real.sqrt 6)⁻¹ * 6 = scale 9 := by
    simp only [scale, ↓reduceIte]
    field_simp
    norm_num
  rw [h6]

/-- Every translated coset in the ternary lift is in the rotated checkerboard. -/
theorem grid_in_six (s t : ℤ) (z : Period) :
    ∃ w : Checker, six (checkerPoint w) = scale 9 • (gridVec s t + z.val) := by
  obtain ⟨⟨b,u⟩,rfl⟩ := cosetPoint_bijective.surjective z
  let d : ℤ := if b then 1 else 0
  let w : IntVec := ![2*u 0-u 2-u 3, 2*u 1-u 2+u 3+d, u 0+u 1+2*u 2+2*d+s+t,
    u 0-u 1+2*u 3+d+s-t]
  have hw : Even (∑ i, w i) := by
    refine ⟨2*u 0+u 1+u 3+2*d+s, ?_⟩
    simp [w, Fin.sum_univ_four]
    ring
  refine ⟨⟨w,hw⟩, six_scalar _ _ ?_⟩
  ext i
  cases b <;> fin_cases i <;>
    simp [cols, checkerPoint, embed, gridVec, w, cosetPoint, offset, d] <;> ring

/-- The inverse direction needs only evenness of the coordinate sum. -/
theorem six_in_grid (w : Checker) :
    ∃ (s t : ℤ) (z : Period), six (checkerPoint w) = scale 9 • (gridVec s t + z.val) := by
  let u := w.val
  obtain ⟨k,hk⟩ := w.property
  simp only [Fin.sum_univ_four] at hk
  have he : (u 0 : ℝ) + u 1 + u 2 + u 3 = (k : ℝ) + k := by exact_mod_cast hk
  let r : ℝ := ((u 0 : ℝ) + u 1)/2
  let z : Period := ⟨WithLp.toLp 2 ![r,r,r,r-u 0], by
    constructor
    · intro i
      refine ⟨(![u 0+u 1,u 0+u 1,u 0+u 1,u 1-u 0] : IntVec) i, ?_⟩
      fin_cases i <;> simp [r] <;> ring
    · intro i
      refine ⟨(![0,0,0,-u 0] : IntVec) i, ?_⟩
      fin_cases i <;> simp [r]⟩
  refine ⟨k-u 0-2*u 1, k-2*u 0-u 1-u 3, z, six_scalar _ _ ?_⟩
  change cols (embed u) = _
  ext i
  fin_cases i <;> simp [cols, embed, gridVec, z, r] <;> linarith only [he]

def flipSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1
def signs (v : Variant) : I4 → ℝ :=
  ![1,flipSign v.1,flipSign v.2.1,flipSign v.2.2]
def signedIso (v : Variant) : V →ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 fun i => signs v i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp; ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hs (i : I4) : signs v i ^ 2 = 1 := by
      fin_cases i <;> simp [signs, flipSign]
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, mul_pow, hs]

def signed (v : Variant) := ontoIso (signedIso v)

theorem signed_apply (v : Variant) (x : V) (i : I4) :
    signed v x i = signs v i * x i := rfl

theorem signed_twice (v : Variant) (x : V) : signed v (signed v x) = x := by
  ext i
  rw [signed_apply, signed_apply]
  fin_cases i <;> simp [signs, flipSign] <;> split <;> ring

theorem signed_period (v : Variant) (z : Period) : signed v z.val ∈ reciprocal := by
  have hsign (i : I4) : signs v i = 1 ∨ signs v i = -1 := by
    fin_cases i <;> simp [signs, flipSign] <;> tauto
  constructor
  · intro i
    obtain ⟨m,hm⟩ := z.property.1 i
    rw [signed_apply]
    rcases hsign i with h | h
    · exact ⟨m, by simp [h,hm]⟩
    · exact ⟨-m, by push_cast; rw [h]; linarith⟩
  · intro i
    obtain ⟨m,hm⟩ := z.property.2 i
    obtain ⟨n,hn⟩ := z.property.1 0
    rw [signed_apply, signed_apply, show signs v 0 = 1 by rfl, one_mul]
    rcases hsign i with h | h
    · exact ⟨m, by simp [h,hm]⟩
    · exact ⟨-m-n, by push_cast; rw [h]; linarith⟩

def halfGrid (k : I4) : V := WithLp.toLp 2 fun i => (1 - fourSign k i) / 4

theorem half_in_checker (k : I4) (z : Period) :
    ∃ w : Checker, checkerPoint w = scale 4 • (halfGrid k + z.val) := by
  obtain ⟨⟨b,u⟩,rfl⟩ := cosetPoint_bijective.surjective z
  let w : IntVec := fun i => (if k = 0 ∨ i = 0 ∨ i = k then 0 else 1) + 2*u i + (if b then 1 else 0)
  have hw : Even (∑ i, w i) := by
    fin_cases k <;> cases b <;> norm_num [w, Fin.sum_univ_four, Int.even_iff] <;> omega
  refine ⟨⟨w,hw⟩, ?_⟩
  ext i
  cases b <;> simp [w, checkerPoint, embed, halfGrid, fourSign, scale, offset, cosetPoint] <;>
    split <;> ring

theorem checker_in_half (w : Checker) :
    ∃ (k : I4) (z : Period), checkerPoint w = scale 4 • (halfGrid k + z.val) := by
  let d (k i : I4) : ℤ := if k = 0 ∨ i = 0 ∨ i = k then 0 else 1
  have he := w.property
  rw [Int.even_iff, Fin.sum_univ_four] at he
  have hk : ∃ k : I4, ∀ i, (w.val i - d k i - w.val 0) % 2 = 0 := by
    simp [Fin.exists_fin_succ, Fin.forall_fin_succ, d]
    omega
  obtain ⟨k,hk⟩ := hk
  have h₂ (i) : 2 * halfGrid k i = (d k i : ℝ) := by
    simp [halfGrid, fourSign, d]
    split <;> norm_num
  let z : V := (1/2 : ℝ) • checkerPoint w - halfGrid k
  have hz : z ∈ reciprocal := by
    have hf (i) : 2*z i = (w.val i : ℝ) - d k i := by
      simp [z, checkerPoint, embed]
      linarith [h₂ i]
    constructor
    · intro i
      exact ⟨w.val i - d k i, by rw [hf]; push_cast; rfl⟩
    · intro i
      obtain ⟨n,hn⟩ := Int.dvd_of_emod_eq_zero (hk i)
      have hreal : (w.val i : ℝ) - d k i - w.val 0 = 2*(n : ℝ) := by exact_mod_cast hn
      have h₀ := hf 0
      simp [d] at h₀
      exact ⟨n, by linarith [hf i]⟩
  refine ⟨k,⟨z,hz⟩,?_⟩
  change _ = scale 4 • (halfGrid k + ((1/2 : ℝ) • checkerPoint w - halfGrid k))
  rw [add_sub_cancel, smul_smul]
  norm_num [scale]

end Torus.Transfer

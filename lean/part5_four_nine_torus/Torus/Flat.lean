-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Definitions

/-!
Flat distance on the reciprocal checkerboard torus (Section V.5).
Lengths are in turns. The two cosets of the period lattice correspond to
the two possible common signs of a vector of unit phases.
-/
@[expose] public section
noncomputable section
namespace Torus
open scoped Real

namespace Flat

/-- Either common sign represents the same point in the Borel section. -/
def Represents (x : Point) (a : Vec) : Prop := phases a = x.val ∨ phases a = -x.val

def lift (x : Point) : Vec := fun i => (x.val i).arg / (2 * π)

theorem phases_lift (x : Point) : phases (lift x) = x.val := by
  funext i
  rw [phases, lift, turn, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  simpa only [x.property.1, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (x.val i)

theorem represents_lift (x : Point) : Represents x (lift x) := .inl (phases_lift x)

/-- The representative condition agrees with the section map in `Torus.Statements`. -/
theorem represents_iff_project {x : Point} {a : Vec} :
    Represents x a ↔ project (phases a) (fun _ => Complex.norm_exp_ofReal_mul_I _) = x := by
  have hn := no_opposite x (project (phases a) (fun _ => Complex.norm_exp_ofReal_mul_I _))
  rw [Represents, Subtype.ext_iff]
  rcases project_cases (phases a) (fun _ => Complex.norm_exp_ofReal_mul_I _) with hp | hp <;>
    rw [hp] at hn ⊢ <;> simp only [ne_eq, neg_neg, neg_eq_iff_eq_neg] at hn ⊢ <;> tauto

theorem phases_add (a b : Vec) : phases (a + b) = phases a * phases b := by
  funext i
  simp only [phases, Pi.add_apply, Pi.mul_apply, turn, mul_add, Complex.ofReal_add,
    add_mul, Complex.exp_add]

@[simp] theorem phases_zero : phases 0 = 1 := by
  funext i
  simp [phases, turn]

def half (a : Vec) : Vec := fun i => a i + 1 / 2

theorem phases_half (a : Vec) : phases (half a) = -phases a := by
  funext i
  simp only [phases, half, Pi.neg_apply, turn]
  rw [show 2 * π * (a i + 1 / 2) = 2 * π * a i + π by ring, Complex.ofReal_add,
    add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Subtract a possibly different integer in each coordinate. -/
def shift (a : Vec) (n : I4 → ℤ) : Vec := fun i => a i - n i

private theorem turn_eq_iff (s t : ℝ) : turn s = turn t ↔ ∃ n : ℤ, t - n = s := by
  rw [turn, turn, ← Circle.coe_exp, ← Circle.coe_exp, ← Circle.ext_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    push_cast
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    rw [hn]
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨-n, by push_cast; ring⟩

theorem phases_eq_iff (a b : Vec) : phases a = phases b ↔ a ∈ Set.range (shift b) := by
  simp only [funext_iff, phases, turn_eq_iff, Set.mem_range, shift]
  exact Classical.skolem

/-- Changing either representative preserves the entire set of displacements.
The half-period is shared by all four coordinates. -/
theorem displacements_eq {x y : Point} {a b : Vec} (ha : Represents x a)
    (hb : Represents y b) :
    displacements x y = Set.range (shift (a - b)) ∪ Set.range (shift (half (a - b))) := by
  ext d
  rw [Set.mem_union, ← phases_eq_iff, ← phases_eq_iff, phases_half]
  have inj : Function.Injective (fun z : Phases => z * phases b) := by
    intro z w h
    have he := congrArg (fun v : Phases => v * phases (-b)) h
    simpa only [mul_assoc, ← phases_add, add_neg_cancel, phases_zero, mul_one] using he
  rw [← inj.eq_iff, ← inj.eq_iff (a := phases d) (b := -phases (a - b))]
  simp only [neg_mul, ← phases_add (a - b), sub_add_cancel]
  change (phases d * y.val = x.val ∨ phases d * y.val = -x.val) ↔ _
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [ha, hb, mul_neg, neg_neg, neg_eq_iff_eq_neg] <;> tauto

def wrap (a : Vec) : Vec := shift a (fun i => round (a i))

theorem abs_wrap (a : Vec) (i : I4) : |wrap a i| ≤ 1 / 2 := abs_sub_round (a i)

theorem phases_wrap (a : Vec) : phases (wrap a) = phases a :=
  (phases_eq_iff _ _).mpr ⟨_, rfl⟩

theorem euclid_eq_norm (d : Vec) : euclid d = ‖(WithLp.toLp 2 d : EuclideanSpace ℝ I4)‖ := by
  simp [euclid, EuclideanSpace.norm_eq]

private theorem least_shift (a : Vec) :
    IsLeast (euclid '' Set.range (shift a)) (euclid (wrap a)) := by
  refine ⟨⟨wrap a, ⟨_, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (round_le (a i) (n i))

theorem least_displacement {x y : Point} {a b : Vec} (ha : Represents x a)
    (hb : Represents y b) :
    IsLeast (euclid '' displacements x y)
      (min (euclid (wrap (a - b))) (euclid (wrap (half (a - b))))) := by
  rw [displacements_eq ha hb, Set.image_union]
  exact (least_shift _).union (least_shift _)

end Flat

open Flat

/-- For arbitrary representatives this is the infimum over the integer lattice
and its translate by the simultaneous half-period. -/
theorem flat_eq_sInf {x y : Point} {a b : Vec} (ha : Represents x a) (hb : Represents y b) :
    flat x y = sInf (euclid '' (Set.range (shift (a - b)) ∪
      Set.range (shift (half (a - b))))) := by
  rw [flat, displacements_eq ha hb]

/-- The infimum is the smaller of two rounded lengths for *any* lifts. -/
theorem flat_eq_of_representatives {x y : Point} {a b : Vec} (ha : Represents x a)
    (hb : Represents y b) :
    flat x y = min (euclid (wrap (a - b))) (euclid (wrap (half (a - b)))) :=
  (least_displacement ha hb).csInf_eq

theorem flat_isLeast (x y : Point) : IsLeast (euclid '' displacements x y) (flat x y) := by
  rw [flat_eq_of_representatives (represents_lift x) (represents_lift y)]
  exact least_displacement (represents_lift x) (represents_lift y)

theorem flat_le_of_mem {x y : Point} {d : Vec} (hd : d ∈ displacements x y) :
    flat x y ≤ euclid d := (flat_isLeast x y).2 ⟨d, hd, rfl⟩

theorem flat_nonneg (x y : Point) : 0 ≤ flat x y := by
  obtain ⟨d, _, hd⟩ := (flat_isLeast x y).1
  rw [← hd, euclid_eq_norm]
  exact norm_nonneg _

namespace Flat

private theorem norm_turn_sub_one (t : ℝ) : ‖turn t - 1‖ = 2 * |Real.sin (π * t)| := by
  rw [turn, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * t / 2 = π * t by ring, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private theorem turn_lower {t : ℝ} (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖turn t - 1‖ := by
  have hπ := Real.pi_pos
  have h : |π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    linarith [mul_le_mul_of_nonneg_left ht hπ.le]
  rw [norm_turn_sub_one]
  calc
    4 * |t| = 2 * (2 / π * |π * t|) := by
      rw [abs_mul, abs_of_pos hπ]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h) (by norm_num)

private theorem turn_upper (t : ℝ) : ‖turn t - 1‖ ≤ 2 * π * |t| := by
  rw [norm_turn_sub_one]
  calc
    _ ≤ 2 * |π * t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos, mul_assoc]

private theorem norm_step (d : Vec) (y : Point) (i : I4) :
    ‖(phases d * y.val - y.val) i‖ = ‖turn (d i) - 1‖ := by
  change ‖turn (d i) * y.val i - y.val i‖ = _
  calc
    _ = ‖(turn (d i) - 1) * y.val i‖ := by rw [sub_mul, one_mul]
    _ = _ := by rw [norm_mul, y.property.1 i, mul_one]

/-- On the centred unit cube, a coordinate chord is at least four times
the corresponding displacement in turns. The Euclidean norm costs a factor two. -/
theorem euclid_le_of_centered (d : Vec) (y : Point) (hd : ∀ i, |d i| ≤ 1 / 2) :
    2 * euclid d ≤ ‖phases d * y.val - y.val‖ := by
  let z := phases d * y.val - y.val
  have hi (i : I4) : |d i| ≤ ‖z‖ / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact (turn_lower (hd i)).trans ((norm_step d y i).symm.le.trans (norm_le_pi_norm z i))
  suffices euclid d ≤ ‖z‖ / 2 by
    change 2 * euclid d ≤ ‖z‖
    linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    ∑ i, d i ^ 2 ≤ ∑ _i : I4, (‖z‖ / 4) ^ 2 :=
      Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hi i).trans (le_abs_self _))
    _ = _ := by simp [I4]; ring

theorem norm_step_le (d : Vec) (y : Point) :
    ‖phases d * y.val - y.val‖ ≤ 2 * π * euclid d := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [norm_step]
  apply (turn_upper _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [euclid_eq_norm]
  exact PiLp.norm_apply_le (WithLp.toLp 2 d : EuclideanSpace ℝ I4) i

private theorem norm_neg_sub (z w : Phases) : ‖-z - w‖ = ‖z + w‖ := by
  rw [show -z - w = -(z + w) by abel, norm_neg]

end Flat

/-- Comparison with the sup norm of the phase difference, allowing either common sign. -/
theorem two_mul_flat_le (x y : Point) :
    2 * flat x y ≤ min ‖x.val - y.val‖ ‖x.val + y.val‖ := by
  have h : phases (lift x - lift y) * y.val = x.val := by
    rw [← phases_lift y, ← phases_add, sub_add_cancel, phases_lift]
  rw [flat_eq_of_representatives (represents_lift x) (represents_lift y)]
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    simpa only [phases_wrap, h] using
      euclid_le_of_centered _ y (abs_wrap (lift x - lift y))
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    simpa only [phases_wrap, phases_half, neg_mul, h, Flat.norm_neg_sub] using
      euclid_le_of_centered _ y (abs_wrap (half (lift x - lift y)))

theorem flat_le_min (x y : Point) :
    flat x y ≤ min ‖x.val - y.val‖ ‖x.val + y.val‖ :=
  le_trans (by linarith [flat_nonneg x y]) (two_mul_flat_le x y)

/-- The converse comparison holds globally, including at the cut locus. -/
theorem min_le_two_pi_mul_flat (x y : Point) :
    min ‖x.val - y.val‖ ‖x.val + y.val‖ ≤ 2 * π * flat x y := by
  obtain ⟨d, hd, he⟩ := (flat_isLeast x y).1
  rw [← he]
  apply le_trans _ (norm_step_le d y)
  rcases hd with h | h
  · rw [h]
    exact min_le_left _ _
  · rw [h, Flat.norm_neg_sub]
    exact min_le_right _ _

/-! ### Metric properties on the chosen section -/

@[simp] theorem flat_self (x : Point) : flat x x = 0 := by
  apply le_antisymm _ (flat_nonneg x x)
  simpa using (flat_le_min x x).trans (min_le_left _ _)

@[simp] theorem flat_eq_zero_iff {x y : Point} : flat x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hmin := min_le_two_pi_mul_flat x y
    rw [h, mul_zero, min_le_iff] at hmin
    rcases hmin with hsub | hadd
    · exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hsub))
    · exact (no_opposite y x (eq_neg_of_add_eq_zero_left (norm_le_zero_iff.mp hadd))).elim
  · rintro rfl
    exact flat_self _

private theorem flat_le_swap (x y : Point) : flat y x ≤ flat x y := by
  obtain ⟨d, hd, he⟩ := (flat_isLeast x y).1
  have h : phases (-d) * (phases d * y.val) = y.val := by
    rw [← mul_assoc, ← phases_add, neg_add_cancel, phases_zero, one_mul]
  have hn : -d ∈ displacements y x := by
    rcases hd with h' | h'
    · rw [h'] at h
      exact .inl h
    · rw [h', mul_neg, neg_eq_iff_eq_neg] at h
      exact .inr h
  rw [← he]
  simpa only [euclid_eq_norm, WithLp.toLp_neg, norm_neg] using flat_le_of_mem hn

theorem flat_comm (x y : Point) : flat x y = flat y x :=
  le_antisymm (flat_le_swap y x) (flat_le_swap x y)

theorem flat_triangle (x y z : Point) : flat x z ≤ flat x y + flat y z := by
  obtain ⟨d, hd, he⟩ := (flat_isLeast x y).1
  obtain ⟨e, hf, hg⟩ := (flat_isLeast y z).1
  have h : d + e ∈ displacements x z := by
    change phases (d + e) * z.val = x.val ∨ phases (d + e) * z.val = -x.val
    rw [phases_add, mul_assoc]
    rcases hf with hf | hf
    · rw [hf]
      exact hd
    · rw [hf, mul_neg]
      rcases hd with hd | hd
      · exact .inr (congrArg Neg.neg hd)
      · exact .inl (by rw [hd, neg_neg])
  apply (flat_le_of_mem h).trans
  rw [← he, ← hg, euclid_eq_norm, euclid_eq_norm, euclid_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

/-- A common translation cancels before the two cosets are minimized. -/
theorem flat_translate {x y u v : Point} {a b c : Vec}
    (hx : Represents x a) (hy : Represents y b)
    (hu : Represents u (a + c)) (hv : Represents v (b + c)) :
    flat u v = flat x y := by
  rw [flat_eq_of_representatives hu hv, add_sub_add_right_eq_sub,
    flat_eq_of_representatives hx hy]

/-- Joint continuity in the inherited phase topology, with the product sup metric. -/
theorem flat_lipschitz : LipschitzWith 1 (fun p : Point × Point => flat p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨u, v⟩
  simp only [Real.norm_eq_abs, Prod.dist_eq, Subtype.dist_eq, dist_eq_norm,
    NNReal.coe_one, one_mul, abs_le]
  have hx := (two_mul_flat_le x u).trans
    ((min_le_left _ _).trans (le_max_left _ ‖y.val - v.val‖))
  have hy := (two_mul_flat_le y v).trans
    ((min_le_left _ _).trans (le_max_right ‖x.val - u.val‖ _))
  have h₁ := flat_triangle u x v
  have h₂ := flat_triangle u v y
  rw [flat_comm u x] at h₁
  rw [flat_comm v y] at h₂
  constructor
  · linarith only [hx, hy, h₁, flat_triangle x y v]
  · linarith only [hx, hy, h₂, flat_triangle x u y]

@[fun_prop] theorem continuous_flat : Continuous (fun p : Point × Point => flat p.1 p.2) :=
  flat_lipschitz.continuous

end Torus

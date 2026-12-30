-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Upper
public import Torus.ColdDefs
public import Torus.QuadraticBound

/-! Each of the two slopes varies continuously on its own closed range.
The union of the two graphs over a compact set is compact. -/
@[expose] public section
noncomputable section
namespace Torus

open Set Filter Topology Chamber

variable {q : ℝ}

private theorem factor_continuous (hq : 0 < q) (h1 : q < 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ContinuousAt (fun u => p u x) q ∧ ContinuousAt (fun u => D u x) q := by
  have h := Quadratic.tendsto_factors hq h1 hx (tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 q) (𝓝 q))
    (tendsto_const_nhds (x := x)) (Eventually.of_forall fun _ => hx)
  exact ⟨h.1,h.2.1⟩

theorem hot_continuous (hq : 0 < q) (h1 : q < 1) : ContinuousAt Hot.slope q := by
  have ha := factor_continuous hq h1 (show (-1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have hb := factor_continuous hq h1 (show (1/2:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have ht : Hot.T = fun u => D u (1/2) := by
    funext u
    apply tsum_congr
    intro n
    unfold Hot.b dFactor
    rw [show 1 + Theta.r u n * (1/2) = 1 + Theta.r u n / 2 by ring]
  change ContinuousAt (fun u => 14/3 * (p u (-1) * p u (1/2)^3 * Hot.T u)) q
  rw [ht]
  exact continuousAt_const.mul ((ha.1.mul (hb.1.pow 3)).mul hb.2)

private theorem W_continuous_at (hq : 0 < q) (h1 : q < 1) {v : Vec} (hv : v ∈ cube) :
    ContinuousAt (fun u => W u v) q := by
  have h := Quadratic.tendsto_F hq h1 hv (tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 q) (𝓝 q))
    (tendsto_const_nhds (x := (0:ℝ))) (tendsto_const_nhds (x := v))
    (Eventually.of_forall fun _ => hv)
  simpa [ContinuousAt, F] using h

theorem cold_continuous (hq : 0 < q) (h1 : q < 1) : ContinuousAt Cold.slope q := by
  have hv := W_continuous_at hq h1 (show Cold.target ∈ cube from Quadratic.base_mem)
  have hw := W_continuous_at hq h1 (show Cold.other ∈ cube from
    cube_four (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hp : (1-q^2)^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero (show 1-q^2 ≠ 0 by nlinarith)]
  have ht : ContinuousAt (fun u : ℝ => 2 * (u^2)^2 / (1-u^2)^2) q :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hp
  exact (continuousAt_const.mul (hv.sub hw)).add (ht.mul hv)

def slopeGraph (J : Set ℝ) : Set (ℝ × ℝ) :=
  ((fun q => (q, Cold.slope q)) '' (J ∩ Iic (17/20))) ∪
  ((fun q => (q, Hot.slope q)) '' (J ∩ Ici (17/20)))

theorem graph_covers {J : Set ℝ} (h : q ∈ J) : ∃ B, (q,B) ∈ slopeGraph J := by
  rcases le_total q (17/20) with hk | hk
  · exact ⟨_, Or.inl ⟨q,⟨h,hk⟩, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨q,⟨h,hk⟩, rfl⟩⟩

theorem graph_compact {J : Set ℝ} (hc : IsCompact J) (hJ : J ⊆ Ioo 0 1) :
    IsCompact (slopeGraph J) := by
  apply IsCompact.union
  · refine (hc.inter_right isClosed_Iic).image_of_continuousOn ?_
    intro x hx
    exact (continuousAt_id.prodMk
      (cold_continuous (hJ hx.1).1 (hJ hx.1).2)).continuousWithinAt
  · refine (hc.inter_right isClosed_Ici).image_of_continuousOn ?_
    intro x hx
    exact (continuousAt_id.prodMk
      (hot_continuous (hJ hx.1).1 (hJ hx.1).2)).continuousWithinAt

theorem upper_valid (h : 17/20 ≤ q) (h1 : q < 1) : Quadratic.Valid q (Hot.slope q) :=
  ⟨by linarith,h1,upper_plane h h1,Quadratic.hot_rows h h1⟩

theorem graph_valid_of_lower
    (h : ∀ u : ℝ, 0 < u → u ≤ 17/20 → Quadratic.Valid u (Cold.slope u))
    {J : Set ℝ} (hJ : J ⊆ Ioo 0 1) (z : ℝ × ℝ) (hz : z ∈ slopeGraph J) :
    Quadratic.Valid z.1 z.2 := by
  rcases hz with ⟨u,⟨hu,hl⟩,rfl⟩|⟨u,⟨hu,hr⟩,rfl⟩
  · exact h u (hJ hu).1 hl
  · exact upper_valid hr (hJ hu).2

end Torus

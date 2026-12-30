-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteTests

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## The three-coordinate Hessian -/

variable {q B x y z w : ℝ} {u : Vec}

private theorem dot3 (a b c : ℝ) (v : Vec3) :
    ![a,b,c] ⬝ᵥ v = a*v 0 + b*v 1 + c*v 2 := by
  simp [dotProduct, Fin.sum_univ_succ, add_assoc]

private theorem hasSum_loss (hq : 0 < q) (hq1 : q < 1) (u : Vec)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1)
    (v : Vec3) : HasSum (fun n => hessianLoss (A q u) (A q (-u)) x y z v (r q n))
      (M q u x x * (v 0)^2 + M q u y y * (v 1)^2 + M q u z z * (v 2)^2 +
       M q u x y * (2*v 0*v 1) + M q u x z * (2*v 0*v 2) + M q u y z * (2*v 1*v 2)) := by
  have h₁ := ((hasSum_M hq hq1 u hx hx).mul_right ((v 0)^2)).add
    ((hasSum_M hq hq1 u hy hy).mul_right ((v 1)^2))
  have h₂ := (h₁.add ((hasSum_M hq hq1 u hz hz).mul_right ((v 2)^2))).add
    ((hasSum_M hq hq1 u hx hy).mul_right (2*v 0*v 1))
  apply ((h₂.add ((hasSum_M hq hq1 u hx hz).mul_right (2*v 0*v 2))).add
    ((hasSum_M hq hq1 u hy hz).mul_right (2*v 1*v 2))).congr_fun
  intro n
  simp only [hessianLoss, kernelTerm, dRow, dot3]
  ring

private theorem three_first (hq : 0 < q) (hq1 : q < 1)
    (hu : ![x,y,z,w] ∈ cube) (hm : IsMinOn (F q B) cube ![x,y,z,w])
    (hx : -1 < x) (hxy : x < y) (hyz : y < z) (hz : z < 1) : False := by
  have hxi : x ∈ Ioo (-1:ℝ) 1 := ⟨hx,by linarith⟩
  have hyi : y ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hzi : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hz⟩
  have hx' := Ioo_subset_Icc_self hxi
  have hy' := Ioo_subset_Icc_self hyi
  have hz' := Ioo_subset_Icc_self hzi
  have m₁ : B = M q ![x,y,z,w] x y := M_of_distinct hq hq1 hu hm 0 1 hxi hyi hxy.ne
  have m₂ : B = M q ![x,y,z,w] x z := M_of_distinct hq hq1 hu hm 0 2 hxi hzi (hxy.trans hyz).ne
  have m₃ : B = M q ![x,y,z,w] y z := M_of_distinct hq hq1 hu hm 1 2 hyi hzi hyz.ne
  apply three_impossible (A_pos hq hq1 hu) (A_pos hq hq1 (neg_mem_cube hu)).le
    (r_mem hq hq1) (r_strictAnti hq hq1) hx hxy hyz
    ![D q x, D q y, D q z] ![D q (-x), D q (-y), D q (-z)]
  intro v
  refine ⟨_, hasSum_loss hq hq1 _ hx' hy' hz' v, ?_⟩
  have h := line_second_nonneg hq hq1 hu hm
    (line_eventually (v := ![v 0,v 1,v 2,0]) hu (by
      intro i
      fin_cases i
      · exact Or.inr hxi
      · exact Or.inr hyi
      · exact Or.inr hzi
      · exact Or.inl rfl))
  rw [← m₁, ← m₂, ← m₃, M_diag hq hq1 _ hx', M_diag hq hq1 _ hy',
    M_diag hq hq1 _ hz', dot3, dot3]
  simp [ddF,L,L2,Fin.sum_univ_four,E_eq] at h ⊢
  linarith only [h]

theorem noThree_concrete (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (F q B))
    (hu : u ∈ cube) (hm : IsMinOn (F q B) cube u) : NoThree u := by
  intro i j k hi hij hjk hk
  have h₁ : i ≠ j := fun h => hij.ne (congrArg u h)
  have h₂ : i ≠ k := fun h => (hij.trans hjk).ne (congrArg u h)
  have h₃ : j ≠ k := fun h => hjk.ne (congrArg u h)
  have inj : Function.Injective (![i,j,k] : Fin 3 → Fin 4) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (![0,1,2] : Fin 3 → Fin 4)
    ![i,j,k] (by decide) inj
  have e : u ∘ σ = ![u i,u j,u k,u (σ 3)] := by
    funext a
    fin_cases a
    · exact congrArg u (hσ 0)
    · exact congrArg u (hσ 1)
    · exact congrArg u (hσ 2)
    · rfl
  have hm' : IsMinOn (F q B) cube (u ∘ σ) := by
    apply isMinOn_iff.mpr
    intro v hv
    rw [sym.perm]
    exact isMinOn_iff.mp hm v hv
  rw [e] at hm'
  exact three_first hq hq1 (cube_four (cube_iff.mp hu i) (cube_iff.mp hu j)
    (cube_iff.mp hu k) (cube_iff.mp hu _)) hm' hi hij hjk hk

end Torus.Chamber

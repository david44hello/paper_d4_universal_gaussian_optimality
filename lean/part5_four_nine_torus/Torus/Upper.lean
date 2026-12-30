-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Arcs
public import Torus.Triple
public import Torus.Concrete

/-! Applying all the local exclusions to the common slope. -/
@[expose] public section
noncomputable section
namespace Torus

open Chamber (F E targetVec)
variable {q B : ℝ}

theorem F_target (q B : ℝ) : F q B targetVec = target q + 3/4*B := by
  have hop : targetVec = -(![1,-1/2,-1/2,-1/2] : Chamber.Vec) := by
    funext i
    fin_cases i <;> norm_num [targetVec]
  rw [F, hop, Symmetry.W_neg, sym_E.neg, E_tuple, target]
  norm_num
  ring

theorem ArcTests.supporting (h : ArcTests q B) (hq : 0 < q) (h1 : q < 1) :
    SupportingPlane q B := by
  have sym := sym_W hq h1
  apply h.plane hq h1
  apply Chamber.concrete_exclusions hq h1 sym (sym_F hq h1 B)
    (Triple.excluded q B hq h1 sym)
  rw [F_target]
  exact (h.curves hq h1).1.first 1 (by norm_num)

theorem upper_plane (h : 17/20 ≤ q) (h1 : q < 1) :
    SupportingPlane q (Hot.slope q) :=
  (upper_arcs h h1).supporting (by linarith) h1

end Torus

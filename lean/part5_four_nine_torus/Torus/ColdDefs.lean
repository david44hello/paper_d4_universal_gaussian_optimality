-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.Four
public import Torus.Bernstein

@[expose] public section
noncomputable section
namespace Torus.Cold

open Finset
open Torus.Bernstein.Paper (Row)


abbrev V := I4 → ℤ
def lengthSq (v : V) : ℕ := ∑ i, (v i).natAbs ^ 2
def radius (n : ℕ) := Nat.sqrt (2*n)
def box (n : ℕ) : Finset V :=
  Fintype.piFinset (fun _ : I4 => Finset.Icc (-(radius n : ℤ)) (radius n : ℤ))
def sphere (n : ℕ) := (box n).filter (fun v => lengthSq v = 2*n)
def term (c : I4 → ℝ) (v : V) : ℝ :=
  ∏ i, (Polynomial.Chebyshev.T ℝ (v i)).eval (c i)
def shell (n : ℕ) (c : I4 → ℝ) := ∑ v ∈ sphere n, term c v

def row1 (z : ℝ) : I4 → ℝ := ![1, -z/2, -z/2, z^2/2-1]
def row2 (z : ℝ) : I4 → ℝ := ![1, -z/2, -z/2, -z/2]
def row3 (z : ℝ) : I4 → ℝ := ![1, -1, z/2, -z/2]
def row : Row → ℝ → I4 → ℝ
  | .first => row1
  | .second => row2
  | .third => row3

def target : I4 → ℝ := ![1, -1/2, -1/2, -1/2]
def other : I4 → ℝ := ![1, 0, 0, -1]
def E (c : I4 → ℝ) := ∑ i, ∑ j ∈ Ioi i, c i * c j
def slope (q : ℝ) := 4 * (W q target - W q other) +
  2 * (q^2)^2 / (1-q^2)^2 * W q target
def gap (q : ℝ) (c : I4 → ℝ) := W q c - W q target - slope q * (E c + 3/4)

theorem sq_le (v : V) (i : I4) : (v i).natAbs^2 ≤ lengthSq v :=
  single_le_sum (f := fun j => (v j).natAbs^2) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem mem_sphere {n : ℕ} {v : V} : v ∈ sphere n ↔ lengthSq v = 2*n := by
  rw [sphere, mem_filter, and_iff_right_iff_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (v i).natAbs ≤ radius n := Nat.le_sqrt'.mpr ((sq_le v i).trans_eq h)
  rw [mem_Icc]
  omega

theorem target_one (r : Row) (hr : r ≠ .third) : row r 1 = target := by
  cases r <;> norm_num [row, row1, row2, target] at *

theorem other_zero : row .first 0 = other := by norm_num [row, row1, other]

end Torus.Cold

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.Chamber
public import Torus.Four

@[expose] public section
noncomputable section
namespace Torus.Chamber

def E (c : Vec) : ℝ := ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, c i * c j

def F (q B : ℝ) (c : Vec) : ℝ := Torus.W q c - B * E c

end Torus.Chamber

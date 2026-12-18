module

public import CylinderBase
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import AuxAmbientRegular

@[expose] public section

/-! Reassociate the three real coordinates and transport ambient homeomorphisms. -/
namespace Tame.Cylinder
noncomputable section

def coord : Space ≃L[ℝ] Total :=
  toR3L.trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm

theorem coord_apply (x : Space) : coord x = ((x 0,x 1),x 2) := rfl

def realize (G : Total ≃ₜ Total) : Space ≃ₜ Space :=
  coord.toHomeomorph.trans (G.trans coord.symm.toHomeomorph)

theorem realize_apply (G : Total ≃ₜ Total) (x : Space) :
    realize G x = coord.symm (G (coord x)) := rfl

theorem realize_linear (A : Total ≃L[ℝ] Total) :
    PreservesRound (realize A.toHomeomorph) :=
  PreservesRound.linear (coord.trans (A.trans coord.symm))

theorem realize_trans (G H : Total ≃ₜ Total) :
    realize (G.trans H) = (realize G).trans (realize H) := by
  ext x
  simp only [Homeomorph.trans_apply,realize_apply,coord.apply_symm_apply]

end
end Tame.Cylinder

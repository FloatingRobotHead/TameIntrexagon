module

public import PlaneRadius

@[expose] public section

namespace Tame.Cylinder
open Set
noncomputable section
local notation "P" => (ℝ × ℝ)

/-- The closed planar annulus of inner radius a and outer radius b in the maximum norm. -/
def planarBand (a b : ℝ) : Set P := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

/-- Normalize both bands by one homeomorphism of the whole plane. -/
theorem straighten_bands {a r R d : ℝ} (ha : 0 < a) (har : a < r) (hrR : r < R) (hRd : R < d) :
    ∃ f : P ≃ₜ P, f '' planarBand a d = ann 1 ∧ f '' planarBand r R = ann (1/2) :=
  four_radii ha har hrR hRd

end
end Tame.Cylinder

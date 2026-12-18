module

public import Tame.Stability

@[expose] public section

/-!
# The standard polygon in centered coordinates

The normalization agrees with SideCanonicalModel and StandardBraidView in
the analytic project. The first two coordinates are projected to a plane,
then rescaled and translated for the two radial profiles.
-/

namespace Tame.OneHole.Extraction.SideDiagram

abbrev ScreenPlane := ℝ × ℝ

noncomputable def standardVertices : Fin 6 → Space :=
  ![!₂[-1,0,0], !₂[1/4,1/4,1], !₂[1/2,1/4,-1], !₂[0,-1,0],
    !₂[0,1,0], !₂[1,0,-(1/4)]]

noncomputable def centered (p : Space) : ScreenPlane := (16*p 0-1,16*p 1-1)

end Tame.OneHole.Extraction.SideDiagram

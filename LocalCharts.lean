module

public import CommonLoop
public import PlanePatch
public import GraphStraighten
public import RegularPolygon

@[expose] public section

/-!
# Local criteria for passing to polygons

The first criterion concerns the parametrized curve itself.
The second can hold on a plane patch anywhere in an ambient chart.
-/
namespace Tame
open Set

theorem LocallyProjected.polygonal {K : Knot} (h : LocallyProjected K) :
    PolygonalByIsotopy K := by
  obtain ⟨n,inj,iso⟩ := h.inscribed.exists
  exact ⟨n,_,inj,iso⟩

theorem LocallyProjected.tame {K : Knot} (h : LocallyProjected K) :
    IsTame K := h.polygonal.tame

theorem PlanePatch.preserves {H : Space ≃ₜ Space} (h : PlanePatch H) : PreservesRound H := by
  obtain ⟨A,B,S,unk,iso⟩ := h.loop
  exact PreservesRound.of_common_loop (S := A '' S)
    ((PreservesRound.linear A).push unk) (iso.symm.trans ((PreservesRound.linear B).push unk))

end Tame

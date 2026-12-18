module

public import IntrexagonTransfer
public import ProjectedChart

@[expose] public section

/-!
# Local projections and the tame intrexagon theorem

A strictly increasing linear coordinate on each sufficiently short arc
gives an ambient isotopy to an inscribed polygon. The coordinate may
vary from arc to arc. The resulting hexagon has all six vertices on
the original curve.
-/
namespace Tame
open Set

theorem LocallyProjected.intrexagon {K : Knot} (h : LocallyProjected K)
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K :=
  polygonal_by_isotopy_intrexagon h.polygonal ne

/-- A sufficient transfer criterion for the full tame theorem. The
auxiliary loop may depend on the homeomorphism. Its two injective
projections may use different directions. -/
theorem main_of_projected_witnesses
    (witness : ∀ H : Space ≃ₜ Space, ProjectedWitness H) : MainClaim :=
  main_of_round_transfer fun H => (witness H).preserves

end Tame

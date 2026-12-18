module

public import ConeReduction
public import SakumaVI

@[expose] public section

/-!
# The cone and interval reductions with the winding-one theorem proved

The two results keep the distinction between an ambient homeomorphism
to the round circle and an ambient isotopy to that circle.
-/
namespace Tame
open Set

theorem trefoil_or_universal_cones_verified {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ ConeObstruction K :=
  trefoil_or_universal_cones WeakSakuma.winding_one_pl tame ne

theorem cone_alternatives_verified {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ TransferException K ∨ (IntervalObstruction K ∧ ConeObstruction K) :=
  cone_alternatives WeakSakuma.winding_one_pl tame ne

end Tame

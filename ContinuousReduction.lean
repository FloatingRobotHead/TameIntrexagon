module

public import TameProgress
public import OpenPairsResolved

@[expose] public section

/-!
# Reducing the unrestricted statement after closing the open-pairs case

Only the last implication about the planar records remains on the geometric
side of this reduction. Neither topological input is proved here.
-/
namespace Tame
open Ray Ray.Box Set
noncomputable section

/-- The planar conclusion from the two-contact principle needs no smoothness. -/
theorem plane_of_continuous_failure {K : Knot} (hits : TwoHits K)
    (no : ¬ HasTrefoilHexagon K) : ¬ OpenPairs K ∧ PlaneObstruction K :=
  (remaining_geometry hits no).resolve_left (fun h => no h.1.trefoil)

/-- A separate consequence with an explicit additional restriction on the planar
pieces. This restriction is absent from the reduction of MainClaim below. -/
theorem continuous_thin_intrexagon {K : Knot} (hits : TwoHits K)
    (thin : ThinPlanarParts K) : HasTrefoilHexagon K := by
  by_contra no
  exact (plane_of_continuous_failure hits no).2.2.2.1 thin

theorem continuous_straight_intrexagon (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (parts : StraightPlanarParts K) : HasTrefoilHexagon K :=
  continuous_thin_intrexagon (tame.hits weak ne) parts.thin

theorem continuous_no_planar_arc {K : Knot} (hits : TwoHits K)
    (thin : NoPlanarArc K) : HasTrefoilHexagon K :=
  continuous_thin_intrexagon hits thin.straight.thin

/-- An endpoint using the earlier metric exterior hypothesis instead of the
weak winding-one argument. The hypothesis is still an input. -/
theorem incompressible_straight_intrexagon {K : Knot}
    (ext : LocalIncompressible K) (parts : StraightPlanarParts K) :
    HasTrefoilHexagon K :=
  continuous_thin_intrexagon
    (Ray.Box.opposite_hits_of_incompressible (ι := Bool) K ext) parts.thin

/-- The entire surviving geometric case for a knot with no round-circle
homeomorphism, conditional on the winding-one implication. -/
theorem planar_reduction (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ (¬ OpenPairs K ∧ PlaneObstruction K ∧ LinkedTests K ∧
      (SixAligned K ∨ PlaneSquares K)) := by
  rcases linked_alternatives weak tame ne with done|⟨op,_⟩|rem
  · exact Or.inl done
  · exact Or.inl op.trefoil
  exact Or.inr rem

/-- The target nontriviality convention is retained verbatim. -/
theorem continuous_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨
    (HomeomorphicCircle (range K.curve) ∧ ¬ IsUnknot (range K.curve)) ∨
    (¬ OpenPairs K ∧ PlaneObstruction K ∧ LinkedTests K ∧
      (SixAligned K ∨ PlaneSquares K)) := by
  by_cases h : HomeomorphicCircle (range K.curve)
  · exact Or.inr (Or.inl ⟨h,ne⟩)
  exact (planar_reduction weak tame h).imp_right Or.inr

/-- An explicit inventory of the missing implications. No condition on planar
arcs or differentiability is added to MainClaim. -/
theorem main_of_planar_case (weak : WeakSakuma.WindingOnePL)
    (transfer : ∀ K : Knot, IsTame K → HomeomorphicCircle (range K.curve) →
      IsUnknot (range K.curve))
    (plane : ∀ K : Knot, IsTame K → ¬ HomeomorphicCircle (range K.curve) →
      ¬ OpenPairs K → PlaneObstruction K → LinkedTests K → (SixAligned K ∨ PlaneSquares K) →
      HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  have nh : ¬ HomeomorphicCircle (range K.curve) := fun h => ne (transfer K tame h)
  rcases planar_reduction weak tame nh with done|⟨op,p,t,alt⟩
  · exact done
  exact plane K tame nh op p t alt

end
end Tame

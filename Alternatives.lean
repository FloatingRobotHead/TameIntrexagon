module

public import FullSurround
public import SmoothPart
public import PlaneSpan

@[expose] public section

/-! Consequences of the weak winding-one statement. The geometric
alternatives do not assume differentiability, the absence of planar
arcs or any upper bound on the number of secant lines. -/
namespace Tame
open Ray Ray.Box Set
noncomputable section

def PlaneObstruction (K : Knot) : Prop :=
  ForcedPlanes K ∧ Prepared K ∧ ¬ ThinPlanarParts K ∧
    ∃ t, HasFit K t ∧ FourArcs K t

theorem remaining_geometry {K : Knot} (hits : TwoHits K) (no : ¬ HasTrefoilHexagon K) :
    (OpenPairs K ∧ SurroundedPairs K) ∨ (¬ OpenPairs K ∧ PlaneObstruction K) := by
  by_cases h : OpenPairs K
  · exact Or.inl ⟨h,h.surrounding⟩
  have p := prepared hits no h
  exact Or.inr ⟨h,forced_planes hits no h,p,p.not_thin,p.witness⟩

theorem intrexagon_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ (OpenPairs K ∧ SurroundedPairs K) ∨
      (¬ OpenPairs K ∧ PlaneObstruction K) := by
  exact or_iff_not_imp_left.mpr (remaining_geometry (tame.hits weak ne))

/-- This form uses precisely the nontriviality predicate in MainClaim.
In the first exceptional case there is an ambient homeomorphism onto
the round circle despite the stipulated absence of an ambient isotopy. -/
theorem original_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨
    (HomeomorphicCircle (range K.curve) ∧ ¬ IsUnknot (range K.curve)) ∨
    (OpenPairs K ∧ SurroundedPairs K) ∨ (¬ OpenPairs K ∧ PlaneObstruction K) := by
  by_cases homeo : HomeomorphicCircle (range K.curve)
  · exact Or.inr (Or.inl ⟨homeo,ne⟩)
  rcases intrexagon_alternatives weak tame homeo with done|other
  · exact Or.inl done
  exact Or.inr (Or.inr other)

theorem trefoil_of_thin_parts {K : Knot} (hits : TwoHits K)
    (small : ¬ OpenPairs K) (thin : ThinPlanarParts K) : HasTrefoilHexagon K := by
  by_contra no
  exact (prepared hits no small).not_thin thin

theorem c2_intrexagon_with_straight_arcs (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (smooth : ContDiff ℝ 2 K.curve) (thin : ThinPlanarParts K) : HasTrefoilHexagon K :=
  trefoil_of_thin_parts (tame.hits weak ne) (no_openPairs_c2 smooth) thin

theorem c2_stable_with_straight_arcs (weak : WeakSakuma.WindingOnePL)
    (stable : StableUpToLinear) {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve))
    (smooth : ContDiff ℝ 2 K.curve) (thin : ThinPlanarParts K) : HasTrefoilHexagon K :=
  trefoil_of_thin_parts (tame.hits_of_stable weak stable ne) (no_openPairs_c2 smooth) thin

/-- Explicit interface for the unfinished implications. No input here is
declared as an axiom. The two geometric inputs are only required for
knots with the given nontriviality and tameness hypotheses. -/
theorem main_of_remaining (weak : WeakSakuma.WindingOnePL)
    (transfer : ∀ K : Knot, IsTame K → HomeomorphicCircle (range K.curve) →
      IsUnknot (range K.curve))
    (surround : ∀ K : Knot, IsTame K → ¬ HomeomorphicCircle (range K.curve) →
      OpenPairs K → SurroundedPairs K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ HomeomorphicCircle (range K.curve) →
      ¬ OpenPairs K → PlaneObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  have nh : ¬ HomeomorphicCircle (range K.curve) := fun h => ne (transfer K tame h)
  rcases intrexagon_alternatives weak tame nh with done|⟨op,s⟩|⟨nop,p⟩
  · exact done
  · exact surround K tame nh op s
  exact plane K tame nh nop p

end
end Tame

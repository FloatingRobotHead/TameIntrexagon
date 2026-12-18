module

public import LinkedTests

@[expose] public section

/-! Entry points for the current reduction. The original target still
requires a transfer result and two geometric implications. -/
namespace Tame
open Set Ray.Box
noncomputable section

theorem StableUpToLinear.transfer (stable : StableUpToLinear)
    {S : Set Space} (h : HomeomorphicCircle S) : IsUnknot S := by
  obtain ⟨H,e⟩ := h
  apply (stable.preserves H).pullback
  rw [e]
  exact AmbientIsotopic.refl _

theorem alternatives_for_main_claim (weak : WeakSakuma.WindingOnePL)
    {K : Knot} (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨
    (HomeomorphicCircle (range K.curve) ∧ ¬ IsUnknot (range K.curve)) ∨
    (OpenPairs K ∧ SurroundedPairs K ∧ SixAligned K) ∨
    (¬ OpenPairs K ∧ PlaneObstruction K ∧ LinkedTests K ∧ (SixAligned K ∨ PlaneSquares K)) := by
  by_cases homeo : HomeomorphicCircle (range K.curve)
  · exact Or.inr (Or.inl ⟨homeo,ne⟩)
  rcases linked_alternatives weak tame homeo with h|h
  · exact Or.inl h
  exact Or.inr (Or.inr h)

theorem main_of_linked_tests (weak : WeakSakuma.WindingOnePL)
    (transfer : ∀ K : Knot, IsTame K → HomeomorphicCircle (range K.curve) →
      IsUnknot (range K.curve))
    (surround : ∀ K : Knot, IsTame K → ¬ HomeomorphicCircle (range K.curve) →
      OpenPairs K → SurroundedPairs K → SixAligned K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ HomeomorphicCircle (range K.curve) →
      ¬ OpenPairs K → PlaneObstruction K → LinkedTests K → (SixAligned K ∨ PlaneSquares K) →
      HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  have nh : ¬ HomeomorphicCircle (range K.curve) := fun h => ne (transfer K tame h)
  rcases linked_alternatives weak tame nh with done|⟨op,s,align⟩|⟨nop,p,t,alt⟩
  · exact done
  · exact surround K tame nh op s align
  exact plane K tame nh nop p t alt

theorem no_six_with_straight_arcs (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (small : ¬ SixAligned K) (parts : StraightPlanarParts K) : HasTrefoilHexagon K :=
  trefoil_of_thin_parts (tame.hits weak ne) (fun h => small h.has_six) parts.thin

theorem patches_of_stable (weak : WeakSakuma.WindingOnePL) (stable : StableUpToLinear)
    {K : Knot} (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve))
    (patches : DenseSmoothPatches K) (parts : StraightPlanarParts K) : HasTrefoilHexagon K :=
  intrexagon_with_patches weak tame (fun h => ne (stable.transfer h)) patches parts

end
end Tame

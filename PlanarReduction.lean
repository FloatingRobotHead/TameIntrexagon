module

public import IntervalReduction
public import MarkerEndpoint
public import ArcMoving
public import FarRatio

@[expose] public section

/-!
# Remaining interval configurations

Absence of a trefoil forces a concrete inequality at an extremal contact
and one-sided bounds on the two parts of a marked arm. These restrictions
are consequences of failure, with no new hypothesis on the input knot.
-/
namespace Tame
open Set Filter Topology
namespace Arc

def ContactRestriction (K : Knot) : Prop :=
  ∀ (H X F : Space →ₗ[ℝ] ℝ) (d w u v r s t m : ℝ),
    Ends K H d w u v → Across w r s t u v →
    coord K F u v = 1 → coord K X u v = 0 →
    0 < coord K X u r → coord K X u s < 0 → 0 < coord K X u t → m < 1 →
    (coord K F u t - m)*coord K X u s = (coord K F u s - m)*coord K X u t →
    ∃ z ∈ uIcc r s, coord K X u z = 0 ∧
      ((∀ i ∈ uIcc r z, i ≠ z → coord K X u i ≠ 0) ∨
       (∀ i ∈ uIcc z s, i ≠ z → coord K X u i ≠ 0)) ∧
      (coord K F u z ≤ 0 ∨ m ≤ coord K F u z)

theorem contact_restriction {K : Knot} (no : ¬ HasTrefoilHexagon K) :
    ContactRestriction K := by
  intro H X F d w u v r s t m ends ord fv xv pr ns pt hm st
  by_contra fail
  refine no (replacement ends ord fv xv pr ns pt hm st ?_)
  intro z hz xz extremal
  exact ⟨lt_of_not_ge fun bad => fail ⟨z,hz,xz,extremal,Or.inl bad⟩,
    lt_of_not_ge fun bad => fail ⟨z,hz,xz,extremal,Or.inr bad⟩⟩

end Arc

def PlanarRemainder (K : Knot) : Prop :=
  IntervalObstruction K ∧ Arc.ContactRestriction K ∧ Triangle.ArmRestriction K ∧
    Triangle.EndpointRestriction K

theorem remaining_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ TransferException K ∨ PlanarRemainder K := by
  apply or_iff_not_imp_left.mpr
  intro no
  rcases interval_alternatives weak tame ne with found|exception|interval
  · exact (no found).elim
  · exact Or.inl exception
  exact Or.inr ⟨interval,Arc.contact_restriction no,Triangle.arm_restriction no,
    Triangle.endpoint_restriction no⟩

theorem main_of_planar_remainder (weak : WeakSakuma.WindingOnePL)
    (transfer : ∀ K : Knot, IsTame K → TransferException K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      PlanarRemainder K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases remaining_alternatives weak tame ne with found|exception|rest
  · exact found
  · exact transfer K tame exception
  exact plane K tame ne rest

end Tame

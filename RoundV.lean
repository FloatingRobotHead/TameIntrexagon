module

public import Alternatives
public import DenseSmooth

@[expose] public section

/-! The theorem for curves with densely distributed smooth patches.
No lower bound on the size of such an interval is imposed. -/
namespace Tame
open Ray Ray.Box Set
noncomputable section

def DenseSmoothPatches (K : Knot) : Prop :=
  ∀ U : Set ℝ, IsOpen U → U.Nonempty →
    ∃ V : Set ℝ, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      ∃ g : ℝ → Space, ContDiff ℝ 2 g ∧ Set.EqOn g K.curve V

theorem dense_smooth_intrexagon (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (patches : DenseSmoothPatches K) (thin : ThinPlanarParts K) : HasTrefoilHexagon K :=
  trefoil_of_thin_parts (tame.hits weak ne) (no_openPairs_dense patches) thin

theorem dense_smooth_no_plane (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (patches : DenseSmoothPatches K) (thin : NoPlanarArc K) : HasTrefoilHexagon K :=
  intrexagon_of_no_openPairs weak tame ne thin (no_openPairs_dense patches)

theorem dense_smooth_with_witness (weak : WeakSakuma.WindingOnePL)
    {K : Knot} {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v)) (im : H '' range K.curve = range (polygonMap v))
    (reg : PreservesRound H) (ne : ¬ IsUnknot (range K.curve))
    (patches : DenseSmoothPatches K) (thin : ThinPlanarParts K) : HasTrefoilHexagon K :=
  trefoil_of_thin_parts (hits_of_witness weak v H inj im reg ne) (no_openPairs_dense patches) thin

theorem dense_smooth_or_plane (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (patches : DenseSmoothPatches K) : HasTrefoilHexagon K ∨ PlaneObstruction K := by
  rcases intrexagon_alternatives weak tame ne with done|⟨op,_⟩|⟨_,p⟩
  · exact Or.inl done
  · exact (no_openPairs_dense patches op).elim
  exact Or.inr p

end
end Tame

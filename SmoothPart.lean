module

public import Osculating
public import ForcedPlane

@[expose] public section

/-! Differentiability is used exclusively to exclude the rectangle of
six-secants. The speed and curvature may vanish. -/
namespace Tame
open Ray Ray.Box Set
noncomputable section

theorem c2_of_hits {K : Knot} (hits : TwoHits K) (smooth : ContDiff ℝ 2 K.curve)
    (thin : NoPlanarArc K) : HasTrefoilHexagon K := by
  rcases geometry hits with h|h|h
  · exact h
  · exact (no_openPairs_c2 smooth h).elim
  obtain ⟨_,_,plane⟩ := h.witness
  exact (plane.arc thin).elim

theorem c2_intrexagon (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (smooth : ContDiff ℝ 2 K.curve) (thin : NoPlanarArc K) : HasTrefoilHexagon K :=
  c2_of_hits (tame.hits weak ne) smooth thin

theorem c2_intrexagon_of_regular_witness (weak : WeakSakuma.WindingOnePL)
    {K : Knot} {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v)) (im : H '' range K.curve = range (polygonMap v))
    (a : Space) (A : Space ≃L[ℝ] Space) (d : HasFDerivAt H A.toContinuousLinearMap a)
    (ne : ¬ IsUnknot (range K.curve)) (smooth : ContDiff ℝ 2 K.curve)
    (thin : NoPlanarArc K) : HasTrefoilHexagon K :=
  c2_of_hits (hits_of_witness weak v H inj im (PreservesRound.regular H a A d) ne) smooth thin

theorem c2_intrexagon_of_stable (weak : WeakSakuma.WindingOnePL)
    (stable : StableUpToLinear) {K : Knot} (tame : IsTame K)
    (ne : ¬ IsUnknot (range K.curve)) (smooth : ContDiff ℝ 2 K.curve)
    (thin : NoPlanarArc K) : HasTrefoilHexagon K :=
  c2_of_hits (tame.hits_of_stable weak stable ne) smooth thin

end
end Tame

module

public import IntervalReduction

@[expose] public section

/-!
# Transferring the unknot by a single loop

The auxiliary loop may be anywhere in space and need not meet the knot.
Conjugating its unknot isotopy by the ambient chart relates its image to
the chart image of the round circle.
-/
namespace Tame
open Set

theorem PreservesRound.of_common_loop {H : Space ≃ₜ Space} {S : Set Space}
    (hS : IsUnknot S) (hHS : IsUnknot (H '' S)) : PreservesRound H :=
  (AmbientIsotopic.conjugate hS H).symm.trans hHS

theorem preservesRound_iff_common_loop (H : Space ≃ₜ Space) :
    PreservesRound H ↔ ∃ S : Set Space, IsUnknot S ∧ IsUnknot (H '' S) := by
  constructor
  · intro h
    exact ⟨roundCircle, AmbientIsotopic.refl _, h⟩
  · rintro ⟨S,hS,hHS⟩
    exact PreservesRound.of_common_loop hS hHS

theorem TransferException.no_common_loop {K : Knot} (ex : TransferException K)
    {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v))
    (im : H '' range K.curve = range (polygonMap v)) :
    ¬ ∃ S : Set Space, IsUnknot S ∧ IsUnknot (H '' S) :=
  fun h => (ex.2.2 n v H inj im).2 ((preservesRound_iff_common_loop H).mpr h)

end Tame

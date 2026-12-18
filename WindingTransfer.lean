module

public import Tube
public import AuxAmbientRegular
public import Tame.ContinuumResult

@[expose] public section

/-!
# Using precisely the winding-one input

Here the sole knot exterior theorem supplied as an argument is
WeakSakuma.WindingOnePL.  We also separate the action on a round circle
of an arbitrary homeomorphism used in the definition of tameness.
-/
namespace Tame
open Set Ray.Box
noncomputable section

def HomeomorphicCircle (S : Set Space) : Prop :=
  ∃ H : Space ≃ₜ Space, H '' S = roundCircle

theorem IsUnknot.homeomorphic {S : Set Space} (h : IsUnknot S) : HomeomorphicCircle S := by
  obtain ⟨G,_,_,_,e⟩ := h
  exact ⟨_,e⟩

theorem polygon_hits_or_unknot (weak : WeakSakuma.WindingOnePL)
    {K : Knot} {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v)) (im : H '' range K.curve = range (polygonMap v)) :
    TwoHits K ∨ IsUnknot (H '' range K.curve) := by
  obtain ⟨F,c,pl⟩ := polygon_chart v H inj im
  by_cases h : TwoHits K
  · exact Or.inl h
  have u := (weak F c.continuous c.injective c.interior pl (c.total_of_failure h)).2.2
  right
  apply isUnknot_of_toR3
  rw [← c.image] at u
  rw [← image_comp]
  exact u

theorem IsTame.hits (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (h : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) : TwoHits K := by
  obtain ⟨_,v,H,inj,im⟩ := h
  apply (polygon_hits_or_unknot weak v H inj im).resolve_right
  intro u
  obtain ⟨G,e⟩ := u.homeomorphic
  apply ne
  exact ⟨H.trans G,(image_comp G H _).trans e⟩

theorem hits_of_witness (weak : WeakSakuma.WindingOnePL)
    {K : Knot} {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v)) (im : H '' range K.curve = range (polygonMap v))
    (reg : PreservesRound H) (ne : ¬ IsUnknot (range K.curve)) : TwoHits K :=
  (polygon_hits_or_unknot weak v H inj im).resolve_right (fun h => ne (reg.pullback h))

theorem IsTame.hits_of_stable (weak : WeakSakuma.WindingOnePL)
    (stable : StableUpToLinear) {K : Knot} (h : IsTame K)
    (ne : ¬ IsUnknot (range K.curve)) : TwoHits K := by
  obtain ⟨_,v,H,inj,im⟩ := h
  exact hits_of_witness weak v H inj im (stable.preserves H) ne

theorem intrexagon_disconnected (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (thin : NoPlanarArc K) (small : ¬ SixSecantContinuum K) : HasTrefoilHexagon K :=
  intrexagon_of_no_sixSecantContinuum K (tame.hits weak ne) thin small

end
end Tame

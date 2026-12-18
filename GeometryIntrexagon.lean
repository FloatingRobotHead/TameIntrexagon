module

public import StrongChoice
public import EqualSignsPatch

@[expose] public section

/-!
# Inscribed trefoil hexagons

The two-color winding argument now ends in an actual inscribed trefoil.
No condition on the planar sections remains. In particular the theorem
applies to every tame knot which no ambient homeomorphism carries to a
round circle, and to every regular C¹ knot which is not ambient isotopic
to a round circle.

The final reduction separates the two notions of triviality. The
original MainClaim uses ambient isotopy in its hypothesis.
-/
namespace Tame
open Set Ray Ray.Box

theorem uniform_intrexagon {K : Knot} (hits : UniformManyHits K) : HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨D,P,I,E,marked,seam,⟨hp,sec,start,last,records⟩,survive⟩ :=
    opposing_survives hits no
  apply survive
  intro O op sub
  obtain ⟨Z,compact,inc,cover,clopen,sat,field⟩ :=
    D.remove marked seam hp sec E start last records (half_pos D.he) op sub
  exact ⟨Z,⟨compact,clopen,sat,field⟩,cover,inc⟩

variable {K : Knot}

theorem tame_intrexagon_of_no_homeomorphism (tame : IsTame K)
    (ne : ¬ HomeomorphicCircle (range K.curve)) : HasTrefoilHexagon K :=
  uniform_intrexagon (tame.uniform_many_hits WeakSakuma.winding_one_pl ne)

theorem regular_C1_intrexagon (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K :=
  uniform_intrexagon (regular_uniform_hits h nz ne)

theorem polygonal_by_isotopy_intrexagon (p : PolygonalByIsotopy K)
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K :=
  uniform_intrexagon (p.uniform_hits ne)

theorem tame_intrexagon_or_transfer (tame : IsTame K)
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K ∨ ResidualTransfer K := by
  rcases tame_alternatives tame ne with done|exc|obs
  · exact Or.inl done
  · exact Or.inr exc
  exact Or.inl (uniform_intrexagon obs.1.1.1)

theorem main_of_round_transfer (transfer : ∀ H : Space ≃ₜ Space, PreservesRound H) :
    MainClaim := by
  intro K tame ne
  apply tame_intrexagon_of_no_homeomorphism tame
  rintro ⟨H,h⟩
  exact ne ((transfer H).pullback (by rw [h]; exact AmbientIsotopic.refl _))

end Tame

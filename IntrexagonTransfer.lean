module

public import GeometryIntrexagon
public import RoundTransferReduction

@[expose] public section

/-! # Endpoints for the original parametrized circle -/
namespace Tame
open Set

variable {K : Knot}

theorem arbitrary_polygon_intrexagon {n : ℕ} (v : Fin (n+3) → Space)
    (inj : Function.Injective (polygonMap v))
    (eq : range K.curve = range (polygonMap v))
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K :=
  polygonal_by_isotopy_intrexagon ⟨n,v,inj,by rw [eq]; exact AmbientIsotopic.refl _⟩ ne

theorem PeriodicLoopChart.intrexagon (p : PeriodicLoopChart K)
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K :=
  uniform_intrexagon (p.uniform_hits ne)

theorem tame_intrexagon_or_aperiodic (tame : IsTame K)
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K ∨ AperiodicTransfer K :=
  (tame_intrexagon_or_transfer tame ne).imp_right ResidualTransfer.aperiodic

theorem main_of_common_round_loop
    (common : ∀ H : Space ≃ₜ Space, ∃ S : Set Space, IsUnknot S ∧ IsUnknot (H '' S)) :
    MainClaim :=
  main_of_round_transfer fun H => (preservesRound_iff_common_loop H).mpr (common H)

theorem tame_six_points (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) :=
  (tame_intrexagon_of_no_homeomorphism tame ne).unpack

theorem regular_six_points (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) :=
  (regular_C1_intrexagon h nz ne).unpack

end Tame

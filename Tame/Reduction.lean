module

public import Tame.Departure
public import Tame.Reference
public import Tame.Chamber

@[expose] public section

/-!
# Consequences of one reference knot-type identification

The sample is embedded and its three transverse piercings are checked in
Tame.Reference. Tame.Identified supplies the torus identification.
No assumption about the original knot's own polygonal approximations
enters these results.
-/
namespace Tame.Lift
open Model
noncomputable section
variable {p b d : ℝ} {v w : Point}

theorem model_of_sample (h : TrefoilHexagon sample) (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) : ModelTrefoil p v w := by
  rw [sample_model] at h
  exact chamber model_embedded h hb hd sec

theorem model_of_recognition (h : Recognition) (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) : ModelTrefoil p v w :=
  model_of_sample (sample_of_recognition h) hb hd sec

theorem of_invertible_image (K : Knot) (model : ModelTrefoil p v w)
    (t : Fin 6 → ℝ) (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (e : Space ≃ᵃ[ℝ] Space)
    (hit : ∀ i, e (modelSpaceVertex p v w (cyclicIndex i)) = K.curve (t i)) :
    HasTrefoilHexagon K := by
  unfold ModelTrefoil at model
  have type : TrefoilHexagon (K.curve ∘ t) := by
    simpa only [Function.comp_def,hit] using model.affine e
  obtain ⟨emb,m,iso⟩ := type
  exact hexagon_of_cyclic_source_order K t ord width emb m iso

theorem rank_three (ref : TrefoilHexagon sample) (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (K : Knot)
    (t : Fin 6 → ℝ) (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (e : Space ≃ᵃ[ℝ] Space)
    (hit : ∀ i, e (modelSpaceVertex p v w (cyclicIndex i)) = K.curve (t i)) :
    HasTrefoilHexagon K :=
  of_invertible_image K (model_of_sample ref hb hd sec) t ord width e hit

theorem rank_two_four_departures (ref : TrefoilHexagon sample) (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) {K : Knot} (R : Record K p v w) (rank : R.RankTwo)
    {u y z l : Fin 6} (uy : u ≠ y) (uz : u ≠ z) (yz : y ≠ z)
    (ul : u ≠ l) (yl : y ≠ l) (zl : z ≠ l)
    (hu : R.TwoSided u) (hy : R.TwoSided y) (hz : R.TwoSided z)
    {s : ℝ} (hs : s ≠ 0) (hl : R.Offers l s) : HasTrefoilHexagon K :=
  R.of_three_and_fourth (model_of_sample ref hb hd sec) hb.ne' hd.ne' sec rank
    uy uz yz ul yl zl hu hy hz hs hl
end
end Tame.Lift

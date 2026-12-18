module

public import Tame.FrameMap
public import Tame.StandardTorusIdentification
public import Tame.ConnectStandard

@[expose] public section

/-!
# Trefoil identification and the two hits

Pass from the matched sheets over the circle to the standard polygon, then
to the reference hexagon and the whole sector family. No recognition
hypothesis is needed. Hits refer to points on the original curve.
-/
namespace Tame.Lift
open Model
noncomputable section

theorem sample_trefoil : TrefoilHexagon sample := by
  apply sample_of_standard
  have hs : standard = OneHole.Extraction.SideDiagram.standardVertices := by
    simp only [standard, OneHole.Extraction.SideDiagram.standardVertices, neg_div]
  rw [hs]
  exact OneHole.Extraction.SideDiagram.standard_is_mirror_trefoil

variable {p b d : ℝ} {v w : Point}

theorem model_trefoil (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) : ModelTrefoil p v w :=
  model_of_sample sample_trefoil hb hd sec

theorem of_two_hits (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (K : Knot)
    (t : Fin 6 → ℝ) (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (span : Submodule.span ℝ {K.curve (t 1)-K.curve (t 0), K.curve (t 3)-K.curve (t 0),
      K.curve (t 4)-K.curve (t 0)} = ⊤)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    HasTrefoilHexagon K :=
  of_spanning_frame K t ord width span (model_trefoil hb hd sec) red blue

theorem of_planar_departures (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) {K : Knot} (R : Record K p v w) (rank : R.RankTwo)
    {u y z l : Fin 6} (uy : u ≠ y) (uz : u ≠ z) (yz : y ≠ z)
    (ul : u ≠ l) (yl : y ≠ l) (zl : z ≠ l)
    (hu : R.TwoSided u) (hy : R.TwoSided y) (hz : R.TwoSided z)
    {s : ℝ} (hs : s ≠ 0) (hl : R.Offers l s) : HasTrefoilHexagon K :=
  rank_two_four_departures sample_trefoil hb hd sec R rank uy uz yz ul yl zl hu hy hz hs hl

/-- The unperturbed two-ray criterion, stated entirely in geometric data. -/
theorem of_nominal_hits {μ κ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (hb : 1 < b) (hd : 1 < d)
    (hkb : 4 * κ < (b - 1) / b) (hkd : 4 * κ < (d - 1) / d)
    (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (span : Submodule.span ℝ {K.curve (t 1)-K.curve (t 0), K.curve (t 3)-K.curve (t 0),
      K.curve (t 4)-K.curve (t 0)} = ⊤)
    (red : redRay (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 3)) (K.curve (t 4))
      p μ κ b = K.curve (t 2))
    (blue : blueRay (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 3)) (K.curve (t 4))
      p μ κ d = K.curve (t 5)) :
    HasTrefoilHexagon K := by
  have b0 := zero_lt_one.trans hb
  have d0 := zero_lt_one.trans hd
  refine of_spanning_nominal_frame K t b0.ne' d0.ne' ord width span
    (model_trefoil b0 d0 ?_) red blue
  rw [changed_nominal p μ κ b d b0.ne' d0.ne']
  exact sectors hp hp' hm hmp hm' hk hb hd hkb hkd

end
end Tame.Lift

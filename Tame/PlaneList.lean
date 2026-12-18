module

public import Tame.RecordCases
public import Tame.SupportColumns

@[expose] public section

/-!
# One countable list for every choice of stations and perturbations

A single list is chosen from the curve alone, before choosing any
six parameters. At an ordered, separated pair of hits, either the knot
already has an inscribed trefoil, the points are collinear, or all six
are in a plane on the list.
-/
namespace Tame.Lift
open Model
noncomputable section

variable {K : Knot} {p b d : ℝ} {v w : Point}

theorem Record.listed (R : Record K p v w) (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (sep : R.NoTriple)
    (no : ¬ HasTrefoilHexagon K) : {x | R.H x = R.a} ∈ Support.planes K :=
  R.support_plane hb.ne' hd.ne' sec rank (R.atMostTwoSided hb hd sec rank sep no)

/-- Count the actual rank-two record planes simultaneously. -/
theorem countable_record_planes (K : Knot) (no : ¬ HasTrefoilHexagon K) :
    Set.Countable {P : Set Space | ∃ (p b d : ℝ) (v w : Point) (R : Record K p v w),
      0 < b ∧ 0 < d ∧ Sectors (changed p b d v w) ∧ R.RankTwo ∧ R.NoTriple ∧
      P = {x | R.H x = R.a}} := by
  apply (Support.countable_planes K).mono
  rintro _ ⟨p,b,d,v,w,R,hb,hd,sec,rank,sep,rfl⟩
  exact R.listed hb hd sec rank sep no

/-- This conclusion uses only the times and the two frame equations on
the original knot. There is no record, rank, normal, or knot-type input. -/
theorem two_hit_alternatives (K : Knot) (t : Fin 6 → ℝ)
    (ord : StrictMono t) (width : t 5 < t 0 + 1) (sep : Separate K t)
    (hb : 0 < b) (hd : 0 < d) (sec : Sectors (changed p b d v w))
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    HasTrefoilHexagon K ∨ OnLine K t ∨ ∃ P ∈ Support.planes K, ∀ i, K.curve (t i) ∈ P := by
  by_cases no : HasTrefoilHexagon K
  · exact Or.inl no
  right
  obtain ⟨R,rfl,_,_⟩ := (hexagon_or_frame_record K t ord width
    (model_trefoil hb hd sec) red blue).resolve_left no
  by_cases rank : R.RankTwo
  · exact Or.inr (R.support_if_few hb hd sec rank
      (R.atMostTwoSided hb hd sec rank (R.noTriple_of_separate sep) no))
  exact Or.inl (R.onLine_of_not_rank rank)

end
end Tame.Lift

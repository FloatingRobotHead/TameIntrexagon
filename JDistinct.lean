module

public import PairTailFinal
public import PairTailSigns
public import FlatLimitFinal
public import ApproachDeviation
public import JUnlocked
public import SweepReduction

@[expose] public section

/-!
# The two distinct planar components give an intrexagon

The countable exclusions are chosen before the array. In a mixed arm
the paired scales force a collinear limiting frame. Such a limit gives two
anchors on opposite sides and hence equality of slopes on a neighborhood,
which is impossible for a record with just one active position.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

theorem Mixed.Persistent.trefoil (h : Mixed.Persistent A E rev x y s t)
    (seam : A.Seamed) (splice : A.Spliced) (rate : A.Reciprocal)
    (inc : FlatLimit.exclusions K ⊆ L) : HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨m,⟨_,diag⟩,flat,coh⟩ := ((h.diagonals seam splice no).and
    ((h.collinear rate no).and h.coherent)).exists
  obtain ⟨k,p,z,hz,_⟩ := diag (fun _ => 0)
  have sample := fun n => (hz n).2
  obtain ⟨r,dep⟩ := flat k p z sample
  obtain ⟨ψ,v,u,c⟩ := coh k p z sample r
  obtain ⟨w,g,ep,en,l,D,X,test⟩ := c.flat_bracket h inc dep
  exact c.unlocked test (fun n => (sample n).solo_signs) (c.flat_slopes h.mixed no test)

theorem Swept.same (h : Swept A) (no : ¬ HasTrefoilHexagon K)
    (inc : FlatLimit.exclusions K ⊆ L) : A.I = A.J := by
  by_contra ne
  obtain ⟨_,_,_,_,_,_,e,_⟩ := h.distinct ne
  exact no (e.fixed.trefoil h.previous.seam h.splice h.scales inc)

theorem ScaleArray.distinct_trefoil (a : ScaleArray K L) (ne : a.I ≠ a.J)
    (seam : a.Seamed) (splice : a.Spliced) (rate : a.Reciprocal)
    (inc : FlatLimit.exclusions K ⊆ L) : HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨_,_,_,_,_,_,h⟩ := Mixed.persistent_of_distinct a seam no ne
  exact no (h.trefoil seam splice rate inc)

end
end Tame.Ray.Box

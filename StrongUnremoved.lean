module

public import StrongAnchorCover
public import StrongAnchorUniform
public import StrongCombine
public import StrongDisjoint
public import StrongGridVisit

@[expose] public section

/-!
# Some common label survives removal at a prescribed test

All candidate labels come from one finite anchor list. If each could
be removed separately, use disjoint physical neighborhoods to remove
them all at the same test. Compactness then selects finitely many
other tests whose joint ordinary winners must be in the removed
neighborhood. The modified sweep still reaches their complement.
-/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

def ConeTest.Removable (D : ConeTest K) (q : SectionLabel) : Prop :=
  ∀ O : Set FourPoints, IsOpen O → D.B ∩ labelFrames q ⊆ O →
    ∃ Z, D.Removed Z ∧ D.B ∩ labelFrames q ⊆ interior Z ∧ Z ⊆ O

theorem Series.surviving_label (series : Series T R) (tiny : ArbitrarilySmall T)
    (adj : FixedCharts T R) (no : ¬ HasTrefoilHexagon K) (m : ℕ) :
    ∃ P I J b, PinnedCone T R P I J b ∧ ¬ (R m).Removable (P,I,J) := by
  classical
  let s : Set SectionLabel := {q | ∃ b, PinnedCone T R q.1 q.2.1 q.2.2 b}
  have sub : s ⊆ strongLabels (R 0) := fun q h => h.choose_spec.strongLabel 0
  letI : Finite s := ((series.marked 0).strongLabels_finite.subset sub).to_subtype
  by_contra! remove
  let C := fun i : s => (R m).B ∩ labelFrames i.val
  obtain ⟨cc,dis⟩ := (series.marked m).label_subtype sub
  have loc (i : s) : (R m).Removable i.val := by
    obtain ⟨b,pin⟩ := i.property
    exact remove i.val.1 i.val.2.1 i.val.2.2 b pin
  obtain ⟨Z,cut,all⟩ := ConeTest.Removed.combine (R m) C cc dis loc
  let U := interior Z ∪ (R m).Bᶜ
  have op : IsOpen U := isOpen_interior.union (R m).bcompact.isClosed.isOpen_compl
  have cover (P I J b) (pin : PinnedCone T R P I J b) : labelFrames (P,I,J) ⊆ U := by
    intro v hv
    by_cases h : v ∈ (R m).B
    · exact Or.inl (all ⟨(P,I,J),b,pin⟩ ⟨h,hv⟩)
    exact Or.inr h
  let A (n) := Classical.choice ((R n).planes_exist (series.marked n).reg no)
  obtain ⟨tests,_,hm,force⟩ := series.finite_cover tiny A m op cover
  obtain ⟨P,hp,V,sv,conn,visit,x,hx,hb,away⟩ := strong_grid_visit series A tests hm adj no cut
  rcases force P hp V sv conn visit hx with inside|out
  · exact away (interior_subset inside)
  exact out hb

end
end Tame.Ray.Box

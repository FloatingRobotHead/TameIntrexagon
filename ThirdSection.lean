module

public import PersistentArc
public import SupportingPlanes

@[expose] public section

/-!
# A third section component, or one component needing three pieces

Two convex pieces per individual arc suffice in the coincident case.
For distinct arcs the next forced component can be a single point.
-/
namespace Tame
open Set Ray Ray.Box Filter Topology
variable {K : Knot}
namespace Ray.Box
variable {L : Set (Set Space)}

def TwoPieces (K : Knot) (I : Set Space) : Prop :=
  ∃ S T : Set Space, Convex ℝ S ∧ Convex ℝ T ∧ S ⊆ range K.curve ∧ T ⊆ range K.curve ∧ I ⊆ S ∪ T

theorem ScaleArray.coincident_complex (A : ScaleArray K L) (h : UniformManyHits K)
    (eq : A.I = A.J) : ¬ TwoPieces K A.I := by
  obtain ⟨t,fit,h₀,h₁,h₃,h₄,h₂₅⟩ := A.five_in_section h eq
  rintro ⟨S,T,cs,ct,ss,st,cover⟩
  exact five_no_cover fit h₀ h₁ h₃ h₄ h₂₅ cs ct ss st cover

/-- Individual covers can be entirely different from one another.
If there are two intervals, together they must cover the plane section. -/
def SimpleSection (K : Knot) (P : Set Space) : Prop :=
  (∀ I, SectionInterval K P I → TwoPieces K I) ∧
  (∀ I J, SectionInterval K P I → SectionInterval K P J → I ≠ J →
    range K.curve ∩ P ⊆ I ∪ J)

theorem ScaleArray.not_simple (A : ScaleArray K L) (seam : A.Seamed)
    (h : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) : ¬ SimpleSection K A.P := by
  rintro ⟨pieces,two⟩
  by_cases eq : A.I = A.J
  · exact A.coincident_complex h eq (pieces A.I A.pin.left)
  obtain ⟨E,r,x,y,s,t,p⟩ := Mixed.persistent_of_distinct A seam no eq
  exact (two A.I A.J A.pin.left A.pin.right eq p.third.1).elim p.third.2.1 p.third.2.2

end Ray.Box

def SectionTest (K : Knot) : Prop :=
  ∀ P, SpannedByArcs K P → ¬ OneSided K P →
    IsPreconnected (range K.curve ∩ P) ∨ ThreeOnLines K P ∨
    TwoPieceSection K P ∨ SimpleSection K P

theorem intrexagon_of_section_test (h : UniformManyHits K) (test : SectionTest K) :
    HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨A,seam⟩ := ScaleArray.seamed (h.hits (Option Bool)) no countable_empty
  rcases test _ A.pin.span (A.not_supporting h no) with joined|few|pieces|simple
  · exact A.disconnected_section h joined
  · exact A.section_quadrisecant.four few
  · exact A.not_two_pieces h pieces
  exact A.not_simple seam h no simple

theorem regular_section_test (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) (test : SectionTest K) :
    HasTrefoilHexagon K :=
  intrexagon_of_section_test (regular_uniform_hits h nz ne) test

theorem isotopic_section_test (h : PolygonalByIsotopy K)
    (ne : ¬ IsUnknot (range K.curve)) (test : SectionTest K) :
    HasTrefoilHexagon K :=
  intrexagon_of_section_test (h.uniform_hits ne) test

theorem tame_section_test (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (test : SectionTest K) : HasTrefoilHexagon K :=
  intrexagon_of_section_test (tame.uniform_many_hits WeakSakuma.winding_one_pl ne) test

end Tame

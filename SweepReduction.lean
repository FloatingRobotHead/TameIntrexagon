module

public import SweepEndpointList
public import SweepRemaining
public import JoinedReduction
public import SweepSplice
public import SweepCriterion

@[expose] public section

/-!
# The station sweep and the two remaining section configurations

The weak topological theorem is invoked inside the proof. For two
different components, every late row has ordered triples at its middle
scales, and one pentasecant through the fixed endpoint survives the
outer limit. A single component must already contain a trisecant.
-/
namespace Tame
open Set Ray Ray.Box Filter Topology
namespace Ray.Box
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

structure Swept (A : ScaleArray K L) : Prop where
  previous : Joined A
  splice : A.Spliced
  small : A.RaySmall
  scales : A.Reciprocal
  common : A.I = A.J → ¬ NoThreeOnLines A.I
  distinct : A.I ≠ A.J → ∃ (E : PlaneEquation A.P) (b : Bool) (x y s t : ℝ),
    Mixed.Endpoints A E b x y s t ∧
    PinnedPentasecant K A.P A.I A.J b (Mixed.point K b t) ∧
    Mixed.point K b t ∈ Mixed.endpoints K ∧ (Mixed.endpoints K).Countable ∧
    ∀ᶠ m in atTop, (Mixed.Sweep.Samples A E b t y m ∧ Mixed.Sweep.Diagonals A E b t y m) ∧
      Mixed.Sweep.Remaining A E b t y m

theorem ScaleArray.swept (seam : A.Seamed) (splice : A.Spliced) (small : A.RaySmall)
    (scales : A.Reciprocal) (hits : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    Swept A := by
  have joined := ScaleArray.joined seam hits no
  refine ⟨joined,splice,small,scales,?_,?_⟩
  · intro same
    have quad : SectionQuadrisecant K A.P A.I A.I := by
      have q := A.section_quadrisecant
      rwa [← same] at q
    exact quad.common (listed_closed A.pin.listed) A.pin.left
  intro ne
  obtain ⟨E,b,x,y,s,t,e⟩ := joined.distinct ne
  have d := e.fixed.diagonals seam splice no
  exact ⟨E,b,x,y,s,t,e,Mixed.Sweep.pentasecant (d.mono fun _ pass => pass.1),e.fixed.mem_endpoints,
    Mixed.countable_endpoints K,d.and (e.fixed.remaining scales no)⟩

theorem swept_array (hits : UniformManyHits K) (no : ¬ HasTrefoilHexagon K)
    (cl : L.Countable) : ∃ A : ScaleArray K L, Swept A := by
  obtain ⟨A,seam,splice,small,scales⟩ := ScaleArray.spliced_reciprocal (hits.hits (Option Bool)) no cl
  exact ⟨A,ScaleArray.swept seam splice small scales hits no⟩

/-- The component test is local to each nondegenerate component.
The line bound is imposed on the full plane section. -/
def SweepSection (K : Knot) (H : Set Space) : Prop :=
  (∀ I, SectionInterval K H I → TwoPieces K I ∨ NoThreeOnLines I) ∧
    (FourOnLines (range K.curve ∩ H) ∨
      ∀ I J, SectionInterval K H I → SectionInterval K H J → I ≠ J →
        ∀ b P, ¬ PinnedPentasecant K H I J b P)

theorem Swept.excludes (s : Swept A) : ¬ SweepSection K A.P := by
  rintro ⟨arc,rest⟩
  by_cases same : A.I = A.J
  · exact (arc _ A.pin.left).elim (s.previous.shared same) (s.common same)
  obtain ⟨E,b,x,y,u,v,_,five,_⟩ := s.distinct same
  exact rest.elim five.five (fun rule => rule _ _ A.pin.left A.pin.right same _ _ five)

end Ray.Box

def SweepSectionTest (K : Knot) : Prop :=
  ∀ H, SpannedByArcs K H → ¬ OneSided K H →
    IsPreconnected (range K.curve ∩ H) ∨ ThreeOnLines K H ∨ TwoPieceSection K H ∨
      SimpleSection K H ∨ SweepSection K H

variable {K : Knot}

theorem sweep_section_test (hits : UniformManyHits K) (test : SweepSectionTest K) :
    HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨A,h⟩ := swept_array hits no (L := ∅) countable_empty
  rcases test A.P A.pin.span h.previous.cutting with conn|few|pieces|simple|last
  · exact A.disconnected_section hits conn
  · exact A.section_quadrisecant.four few
  · exact h.previous.complex pieces
  · exact A.not_simple h.previous.seam hits no simple
  exact h.excludes last

def SparsePlanes (K : Knot) : Prop :=
  ∀ H, SpannedByArcs K H → ¬ OneSided K H → SparseSection K H

theorem SparsePlanes.sweep (s : SparsePlanes K) : SweepSectionTest K := by
  intro H sp cut
  obtain ⟨component,four⟩ := s H sp cut
  exact .inr (.inr (.inr (.inr ⟨fun I sec => .inr (component I sec),.inl four⟩)))

theorem homeomorphic_sparse (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (s : SparsePlanes K) : HasTrefoilHexagon K :=
  sweep_section_test (tame.uniform_many_hits WeakSakuma.winding_one_pl ne) s.sweep

theorem regular_sparse (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) (s : SparsePlanes K) : HasTrefoilHexagon K :=
  sweep_section_test (regular_uniform_hits h nz ne) s.sweep

theorem isotopic_sparse (p : PolygonalByIsotopy K) (ne : ¬ IsUnknot (range K.curve))
    (s : SparsePlanes K) : HasTrefoilHexagon K :=
  sweep_section_test (p.uniform_hits ne) s.sweep

def SweepObstruction (K : Knot) : Prop :=
  JoinedObstruction K ∧ ¬ SweepSectionTest K ∧
    ∀ L : Set (Set Space), L.Countable → ∃ A : ScaleArray K L, Swept A

theorem sweep_of_failure (hits : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    SweepObstruction K :=
  ⟨joined_of_failure hits no,fun test => no (sweep_section_test hits test),fun _ =>
    swept_array hits no⟩

theorem homeomorphic_sweep (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ SweepObstruction K :=
  or_iff_not_imp_left.mpr (sweep_of_failure (tame.uniform_many_hits WeakSakuma.winding_one_pl ne))

theorem sweep_alternatives (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ ResidualTransfer K ∨ SweepObstruction K := by
  by_cases yes : HasTrefoilHexagon K
  · exact .inl yes
  rcases tame_alternatives tame ne with found|exc|obs
  · exact .inl found
  · exact .inr (.inl exc)
  exact .inr (.inr (sweep_of_failure obs.1.1.1 yes))

theorem main_of_sweep_cases
    (transfer : ∀ K : Knot, IsTame K → ResidualTransfer K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      SweepObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases sweep_alternatives tame ne with done|exc|obs
  · exact done
  · exact transfer K tame exc
  exact plane K tame ne obs

end Tame

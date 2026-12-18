module

public import AnalyticIntrexagon
public import Controlled
public import CoincidentLocal
public import SectionSeparate
public import ArrayContact
public import SecantCriterion

@[expose] public section

/-!
# Combining the winding, displacement, and planar arguments

All statements below use the same input knot, plane, and section components
in the geometric obstruction. There is no winding-one assumption.
-/
namespace Tame
open Set Ray Ray.Box

variable {K : Knot}

namespace Ray.Box

theorem SectionQuadrisecant.four {P I J : Set Space} (h : SectionQuadrisecant K P I J) :
    ¬ ThreeOnLines K P := by
  obtain ⟨e,q,f,g,u,v,eq,qf,fg,ge,pu,pv,ne,hq,hg,_,_,ep,qp,fp,gp,_⟩ := h
  intro few
  apply few (K.curve e) (K.curve f) (knot_distinct K (eq.trans qf) (fg.trans ge))
    u v pu pv ne ⟨mem_range_self _,ep⟩ ⟨mem_range_self _,fp⟩
  · rw [← hq]
    exact ⟨mem_range_self _,qp⟩
  rw [← hg]
  exact ⟨mem_range_self _,gp⟩

def BadSection (K : Knot) (P I J : Set Space) : Prop :=
  SpannedByArcs K P ∧ SectionInterval K P I ∧ SectionInterval K P J ∧
    SectionQuadrisecant K P I J ∧ ¬ IsPreconnected (range K.curve ∩ P) ∧
    (OneSided K P → I ≠ J)

theorem ScaleArray.bad_section {L : Set (Set Space)} (A : ScaleArray K L)
    (hits : UniformManyHits K) : BadSection K A.P A.I A.J :=
  ⟨A.pin.span,A.pin.left,A.pin.right,A.section_quadrisecant,A.disconnected_section hits,
    A.separate_sections hits⟩

/-- Each plane determined by the open arcs in it may use a different
alternative. In the third case the rest of the section may be totally
disconnected, with no cardinality bound. -/
def SectionCondition (K : Knot) : Prop :=
  ∀ P, SpannedByArcs K P →
    IsPreconnected (range K.curve ∩ P) ∨ ThreeOnLines K P ∨
      (OneSided K P ∧ ∀ I J, SectionInterval K P I → SectionInterval K P J → I = J)

theorem BadSection.fails {P I J : Set Space} (bad : BadSection K P I J) :
    ¬ SectionCondition K := by
  obtain ⟨span,l,r,quad,disc,diff⟩ := bad
  intro good
  rcases good P span with conn|few|⟨side,only⟩
  · exact disc conn
  · exact quad.four few
  exact diff side (only I J l r)

end Ray.Box

def CombinedObstruction (K : Knot) : Prop :=
  PlanarRemainder K ∧ ControlledObstruction K ∧
    ∀ L : Set (Set Space), L.Countable → ∃ A : ScaleArray K L,
      A.Pictures ∧ A.Controlled ∧ BadSection K A.P A.I A.J

theorem combined_of_failure (h : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    CombinedObstruction K := by
  have ctrl := controlled_of_failure (h.hits (Option Bool)) no
  refine ⟨⟨intervals_of_failure h no,Arc.contact_restriction no,Triangle.arm_restriction no,
    Triangle.endpoint_restriction no⟩,ctrl,fun L cl => ?_⟩
  obtain ⟨A,pic,bounds⟩ := ctrl.2 L cl
  exact ⟨A,pic,bounds,A.bad_section h⟩

theorem CombinedObstruction.section (obs : CombinedObstruction K) :
    ∃ P I J, BadSection K P I J := by
  obtain ⟨A,_,_,bad⟩ := obs.2.2 ∅ countable_empty
  exact ⟨A.P,A.I,A.J,bad⟩

theorem section_intrexagon (h : UniformManyHits K) (good : SectionCondition K) :
    HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨_,_,_,bad⟩ := (combined_of_failure h no).section
  exact bad.fails good

theorem regular_alternatives (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ CombinedObstruction K :=
  or_iff_not_imp_left.mpr (combined_of_failure (regular_uniform_hits h nz ne))

theorem regular_section_intrexagon (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) (good : SectionCondition K) : HasTrefoilHexagon K :=
  section_intrexagon (regular_uniform_hits h nz ne) good

theorem regular_connected_sections (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve))
    (conn : ∀ P, SpannedByArcs K P → IsPreconnected (range K.curve ∩ P)) :
    HasTrefoilHexagon K :=
  regular_section_intrexagon h nz ne fun P sp => Or.inl (conn P sp)

theorem isotopic_section_intrexagon (p : PolygonalByIsotopy K)
    (ne : ¬ IsUnknot (range K.curve)) (good : SectionCondition K) : HasTrefoilHexagon K :=
  section_intrexagon (p.uniform_hits ne) good

theorem homeomorphic_section_intrexagon (tame : IsTame K)
    (ne : ¬ HomeomorphicCircle (range K.curve)) (good : SectionCondition K) :
    HasTrefoilHexagon K :=
  section_intrexagon (tame.uniform_many_hits WeakSakuma.winding_one_pl ne) good

theorem tame_homeo_alternatives (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ CombinedObstruction K :=
  or_iff_not_imp_left.mpr (combined_of_failure (tame.uniform_many_hits WeakSakuma.winding_one_pl ne))

def ResidualTransfer (K : Knot) : Prop :=
  TransferException K ∧ ¬ UniformManyHits K ∧ ¬ PolygonalByIsotopy K ∧
    ¬ (ContDiff ℝ 1 K.curve ∧ ∀ x, deriv K.curve x ≠ 0)

theorem tame_alternatives (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ ResidualTransfer K ∨ CombinedObstruction K := by
  apply or_iff_not_imp_left.mpr
  intro no
  by_cases h : UniformManyHits K
  · exact Or.inr (combined_of_failure h no)
  rcases interval_alternatives WeakSakuma.winding_one_pl tame ne with found|exc|rest
  · exact (no found).elim
  · exact Or.inl ⟨exc,h,fun p => h (p.uniform_hits ne),fun r => h (regular_uniform_hits r.1 r.2 ne)⟩
  exact (h rest.1).elim

theorem main_of_combined_cases
    (transfer : ∀ K : Knot, IsTame K → ResidualTransfer K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      CombinedObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases tame_alternatives tame ne with found|exc|obs
  · exact found
  · exact transfer K tame exc
  exact plane K tame ne obs

end Tame

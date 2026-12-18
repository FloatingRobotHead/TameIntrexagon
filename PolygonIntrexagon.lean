module

public import JointIntrexagon
public import PolygonPair
public import SectionFive
public import SectionPigeon

@[expose] public section

/-!
# Intrexagons in nontrivial polygons with no four coplanar vertices

A plane may meet many other edges in isolated points. Every nontrivial
section component is covered by the same two adjacent edges, and contains
their common vertex. This fixes the component for all four frame points.
One more contact must be on the same component, contrary to separation.
-/
namespace Tame
open Set Ray Ray.Box
namespace Ray.Box
variable {K : Knot} {P : Set Space}

theorem IsPlane.segment_closed (hp : IsPlane P) : Convex ℝ P := by
  obtain ⟨H,d,_,rfl⟩ := hp
  intro x hx y hy a b _ _ ab
  change H x = d at hx
  change H y = d at hy
  change H _ = d
  rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul,← add_mul,ab,one_mul]

/-- The component through any point of the two pieces contains the junction. -/
theorem SectionInterval.through_join {S T I : Set Space} {a : Space}
    (si : SectionInterval K P I) (hp : IsPlane P) (ha : a ∈ P)
    (cs : Convex ℝ S) (ct : Convex ℝ T)
    (ss : S ⊆ range K.curve) (st : T ⊆ range K.curve)
    (as' : a ∈ S) (at' : a ∈ T) (cover : I ⊆ S ∪ T) :
    I = connectedComponentIn (range K.curve ∩ P) a := by
  obtain ⟨x,hx,_,eq,_⟩ := si
  rw [eq]
  have center : K.curve x ∈ I := by rw [eq]; exact mem_connectedComponentIn ⟨mem_range_self _,hx⟩
  have chord : segment ℝ (K.curve x) a ⊆ range K.curve := by
    rcases cover center with h|h
    · exact (cs.segment_subset h as').trans ss
    exact (ct.segment_subset h at').trans st
  exact connectedComponentIn_eq ((convex_segment (K.curve x) a).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) (subset_inter chord (hp.segment_closed.segment_subset hx ha))
    (right_mem_segment ℝ _ _))

def TwoPieceSection (K : Knot) (P : Set Space) : Prop :=
  ∃ (S T : Set Space) (a : Space), Convex ℝ S ∧ Convex ℝ T ∧
    S ⊆ range K.curve ∧ T ⊆ range K.curve ∧ a ∈ S ∧ a ∈ T ∧
    ∀ I, SectionInterval K P I → a ∈ P ∧ I ⊆ S ∪ T

theorem ScaleArray.not_two_pieces {L : Set (Set Space)} (A : ScaleArray K L)
    (hits : UniformManyHits K) : ¬ TwoPieceSection K A.P := by
  rintro ⟨S,T,a,cs,ct,ss,st,sa,ta,cover⟩
  have all (I) (h : SectionInterval K A.P I) :=
    h.through_join A.pin.span.1 (cover I h).1 cs ct ss st sa ta (cover I h).2
  have eq : A.I = A.J := (all _ A.pin.left).trans (all _ A.pin.right).symm
  obtain ⟨t,fit,h0,h1,h3,h4,h25⟩ := A.five_in_section hits eq
  exact five_no_cover fit h0 h1 h3 h4 h25 cs ct ss st (cover A.I A.pin.left).2

theorem polygon_section {n : ℕ} (v : Fin (n+3) → Space)
    (gp : VertexGeneralPosition v) (trace : range K.curve = range (polygonMap v))
    (hp : IsPlane P) (off : ∃ x, K.curve x ∉ P) : TwoPieceSection K P := by
  obtain ⟨j,hj⟩ := polygon_pair v gp trace hp off
  have edge_sub (i : Fin (n+3)) : segment ℝ (v i) (v (i+1)) ⊆ range K.curve := by
    rw [trace,polygon_trace,segment_eq_image]
    exact fun _ h => mem_iUnion.mpr ⟨i,h⟩
  exact ⟨_,_,v (j+1),convex_segment _ _,convex_segment _ _,edge_sub j,edge_sub (j+1),
    right_mem_segment ℝ _ _,left_mem_segment ℝ _ _,hj⟩

/-- A single plane must meet all of these restrictions simultaneously. -/
def DifficultSection (K : Knot) : Prop :=
  ∃ P I J, BadSection K P I J ∧ ¬ TwoPieceSection K P

theorem difficult_of_failure (hits : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    DifficultSection K := by
  obtain ⟨A,_,_,bad⟩ := (combined_of_failure hits no).2.2 ∅ countable_empty
  exact ⟨A.P,A.I,A.J,bad,A.not_two_pieces hits⟩

end Ray.Box

theorem polygon_intrexagon {K : Knot} {n : ℕ} (v : Fin (n+3) → Space)
    (gp : VertexGeneralPosition v) (inj : Function.Injective (polygonMap v))
    (trace : range K.curve = range (polygonMap v))
    (ne : ¬ IsUnknot (range K.curve)) : HasTrefoilHexagon K := by
  have p : PolygonalByIsotopy K := ⟨n,v,inj,by rw [trace]; exact AmbientIsotopic.refl _⟩
  have hits := p.uniform_hits ne
  by_contra no
  obtain ⟨P,_,_,bad,hard⟩ := difficult_of_failure hits no
  apply hard (polygon_section v gp trace bad.1.1 ?_)
  by_contra! sub
  exact hits.not_planar bad.1.1 (by rintro _ ⟨x,rfl⟩; exact sub x)

end Tame

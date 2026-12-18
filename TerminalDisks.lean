module
public import RecognizeDisk
public import PairedEdge
public import PairedEuler
public import RimCard

/-!
# Two actual disks on the terminal boundary

No vertex beyond the marked curve can be shared. Indeed the union
is a closed family of triangles in the exact boundary. Removing one
face leaves all the edges and preserves the cycle filling property.
The resulting lower bound of two for the Euler characteristic of
the union rules out any extra common vertex.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

namespace Triangulation.Numbering
variable {D : H.Triangulation} {N : D.Numbering} {L A B : Finset (Fin N.sk.f)}

theorem SurfaceData.meet (d : N.SurfaceData L) (em : IsClosedEmbedding H.curve)
    (sa : A ⊆ L) (sb : B ⊆ L) (dis : Disjoint A B) (a : N.SideData A) (b : N.SideData B) :
    N.support A ∩ N.support B = range H.curve := by
  obtain ⟨eq,closed⟩ := d.paired_edge sa sb dis a b
  have sub := Finset.union_subset sa sb
  have two := N.sk.paired_lower N.triangles N.distinct d.thin sub
    (a.connected.1.mono Finset.subset_union_left) closed d.fills
  have verts := N.sk.paired_inter dis a.euler b.euler two eq N.nerve.distinct a.chain.valence
  have joint : N.full.cells A ∩ N.full.cells B = N.full.lines N.rimEdges := by
    rw [N.full.cells_inter dis verts]
    exact congrArg N.full.lines eq
  rw [support,support,← Set.preimage_inter,joint,N.line_trace em]

structure Pair (N : D.Numbering) (A B : Finset (Fin N.sk.f)) : Prop where
  sides : N.SideData A ∧ N.SideData B
  disjoint : Disjoint A B
  outside : N.support A ∪ N.support B ⊆ H.interiorSetᶜ
  meet : N.support A ∩ N.support B = range H.curve
  disks : ∀ C, C = A ∨ C = B → ∃ g : StandardDisk → H.B.X,
    IsClosedEmbedding g ∧ range g = N.support C ∧ ∀ s, g (diskBoundary s) = H.curve s

theorem pair (N : D.Numbering) (cf : Continuous F) (ad : P.Adapted m)
    (v : H.Verified F m) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ A B, N.Pair A B := by
  obtain ⟨L,d⟩ := N.surface_data cf ad v charts
  obtain ⟨A,B,sa,sb,dis,ca,cb⟩ := d.two v.simple
  have a := d.side v.simple sa ca
  have b := d.side v.simple sb cb
  refine ⟨A,B,⟨a,b⟩,dis,union_subset (d.outside_support sa) (d.outside_support sb),
    d.meet v.simple sa sb dis a b,?_⟩
  rintro _ (rfl | rfl)
  · exact a.prescribed v.simple
  · exact b.prescribed v.simple

end Triangulation.Numbering

variable (H)

/-- The two embeddings have the same prescribed boundary parametrization.
Their images are disjoint away from that boundary. -/
def TwoDisks : Prop :=
  ∃ g h : StandardDisk → H.B.X, IsClosedEmbedding g ∧ IsClosedEmbedding h ∧
    (∀ s, g (diskBoundary s) = H.curve s) ∧ (∀ s, h (diskBoundary s) = H.curve s) ∧
    range g ∪ range h ⊆ H.interiorSetᶜ ∧ range g ∩ range h = range H.curve

theorem two_disks (cf : Continuous F) (ad : P.Adapted m) (v : H.Verified F m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (D : H.Triangulation) :
    H.TwoDisks := by
  obtain ⟨N⟩ := D.numbering
  obtain ⟨A,B,d⟩ := N.pair cf ad v charts
  obtain ⟨g,eg,rg,bg⟩ := d.disks A (.inl rfl)
  obtain ⟨k,ek,rk,bk⟩ := d.disks B (.inr rfl)
  exact ⟨g,k,eg,ek,bg,bk,by rw [rg,rk]; exact d.outside,by rw [rg,rk]; exact d.meet⟩

theorem terminal_disks (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m) (v : H.Verified F m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    H.TwoDisks ∧ Spans H.curve H.interiorSet := by
  obtain ⟨D⟩ := H.triangulate cf h em ad
  have top := H.two_disks cf ad v charts D
  refine ⟨top,H.push_top cf charts ?_⟩
  obtain ⟨g,_,eg,_,bg,_⟩ := top
  exact ⟨g,eg,bg,fun _ _ => mem_univ _⟩

end
end WeakSakuma.Presentation.Rise
end

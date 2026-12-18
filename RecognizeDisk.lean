module
public import SurfacePieces
public import PieceSplit
public import PieceInduct
public import CellSingle
public import CellSeam
public import CellIntersection
public import CellJoin
public import StarChart

/-!
# Disk recognition by splitting sets of triangles

Induction cuts a piece along one side or two consecutive sides of a
triangle. The Euler inequality excludes further common vertices. This
makes the combinatorial seam an actual arc in the underlying space.
The image of the resulting disk is precisely the selected subcomplex.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal Simplicial
open scoped Classical
noncomputable section

namespace Terminal.Numbered
variable {V X : Type} [TopologicalSpace X] [T2Space X] {U : V → Set X}
    (S : Numbered U) (mark : X → Set V)

omit [TopologicalSpace X] [T2Space X] in
theorem cells_union (L R : Finset (Fin S.sk.f)) : S.cells (L ∪ R) = S.cells L ∪ S.cells R := by
  ext s
  simp only [cells,Set.mem_setOf_eq,Set.mem_union,Finset.mem_union]
  grind

theorem recognize
    (charts : ∀ t, ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → (S.T t).val = {a,b,c} →
      Nonempty (Chart mark a b c))
    {A : Finset (Fin S.sk.f)} (con : S.sk.dualConnected A) (fr : S.sk.free A)
    (thin : S.sk.thin A) (lower : 1 ≤ S.sk.euler A) :
    EmbeddedFace (mark ⁻¹' S.cells A) (mark ⁻¹' S.border A) := by
  let good (L : Finset (Fin S.sk.f)) := S.regular L ∧
    EmbeddedFace (mark ⁻¹' S.cells L) (mark ⁻¹' S.border L)
  suffices good A from this.2
  refine S.sk.piece_induct S.nerve
    (fun {B} => S.sk.piece_upper B S.tri S.dis)
    (fun {_} => S.sk.split_piece_of_free) good ?_ ?_ con fr thin lower
  · intro t
    obtain ⟨reg,a,b,c,ab,ac,bc,eq,face,rim⟩ := S.cell_single t
    obtain ⟨ch⟩ := charts t ab ac bc eq
    refine ⟨reg,?_⟩
    rw [face,rim]
    exact ch.triangle.embedded
  · rintro L R dis th ⟨t,_,ne,sub,small⟩ verts ⟨rL,hL⟩ ⟨rR,hR⟩
    obtain ⟨reg,shared,res⟩ := S.cell_join dis th verts rL rR
    obtain ⟨legs,a,b,c,ab,ac,bc,eq,seam,tips⟩ := S.cell_seam _ t ne sub small
    obtain ⟨ch⟩ := charts t ab ac bc eq
    have j : Chart.Join legs a b c (S.cells L) (S.border L) (S.cells R) (S.border R)
        (S.border (L ∪ R)) := by
      exact ⟨(S.cells_inter dis verts).trans seam,by rwa [← seam],by rwa [← seam,← tips]⟩
    refine ⟨reg,?_⟩
    rw [S.cells_union,preimage_union]
    exact hL.glue_arc hR (ch.arcData j)
end Terminal.Numbered

namespace Presentation.Rise.Triangulation.Numbering
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} {D : H.Triangulation}
  {N : D.Numbering} {L A : Finset (Fin N.sk.f)}

abbrev support (N : D.Numbering) (A : Finset (Fin N.sk.f)) : Set H.B.X :=
  D.mark ⁻¹' N.full.cells A

theorem line_trace (N : D.Numbering) (em : IsClosedEmbedding H.curve) :
    range H.curve = D.mark ⁻¹' N.full.lines N.rimEdges := by
  rw [D.edge_trace N.sk N.v N.nerve em]
  ext x
  simp only [mem_iUnion,mem_preimage,Numbered.lines,mem_setOf_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨D.mark_nonempty x,i,hi,fun v hv =>
      (N.endpoints i v).mpr (h v ((D.in_star_iff x v).mp hv))⟩
  rintro ⟨_,i,hi,h⟩
  exact ⟨i,hi,fun v hv => (N.endpoints i v).mp (h ((D.in_star_iff x v).mpr hv))⟩

theorem SideData.embedded (a : N.SideData A) (em : IsClosedEmbedding H.curve) :
    EmbeddedFace (N.support A) (range H.curve) := by
  have h := N.full.recognize D.mark (fun t => D.star_chart (N.face t))
    a.connected a.free a.thin a.euler.ge
  rw [N.line_trace em,← a.rim]
  exact h

theorem SurfaceData.outside_support (d : N.SurfaceData L) (sub : A ⊆ L) :
    N.support A ⊆ H.interiorSetᶜ := by
  rintro x ⟨_,t,ht,hx⟩
  exact d.outside t (sub ht) x hx

theorem SideData.prescribed (a : N.SideData A) (em : IsClosedEmbedding H.curve) :
    ∃ g : StandardDisk → H.B.X, IsClosedEmbedding g ∧ range g = N.support A ∧
      ∀ s, g (diskBoundary s) = H.curve s :=
  (a.embedded em).prescribe em.isEmbedding rfl

end Presentation.Rise.Triangulation.Numbering
end
end WeakSakuma
end

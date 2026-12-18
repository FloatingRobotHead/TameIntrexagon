module
public import VertexConnected
public import VertexInj
public import VertexEuler
public import VertexDual
public import VertexRim
public import VertexChart

/-!
# The opposite link at a boundary vertex is a PL disk

The link triangles are precisely the tetrahedra through the vertex.
Their incidence numbers, Euler bound and dual connectedness allow
disk recognition with the projected affine triangle charts.
-/
@[expose] public section
/- The nerve lives in the ambient space, while the realization lives
inside its opposite link. Allow distinct spaces in PL recognition. -/
namespace WeakSakuma.Terminal.Numbered
open Set Function Topology Simplicial
open scoped Classical
noncomputable section

variable {V X Y : Type} [TopologicalSpace X] [T2Space X] {U : V → Set Y}
    (S : Numbered U) (mark : X → Set V)

private theorem pl_recognize_external (q : X → R3) (inj : Injective q)
    (charts : ∀ t, ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → (S.T t).val = {a,b,c} →
      ∃ ch : Chart mark a b c, SimplexForm (q ∘ ch.f))
    {A : Finset (Fin S.sk.f)} (con : S.sk.dualConnected A) (fr : S.sk.free A)
    (thin : S.sk.thin A) (lower : 1 ≤ S.sk.euler A) :
    PLFace q (mark ⁻¹' S.cells A) (mark ⁻¹' S.border A) := by
  let good (L : Finset (Fin S.sk.f)) := S.regular L ∧
    PLFace q (mark ⁻¹' S.cells L) (mark ⁻¹' S.border L)
  suffices good A from this.2
  refine S.sk.piece_induct S.nerve
    (fun {B} => S.sk.piece_upper B S.tri S.dis)
    (fun {_} => S.sk.split_piece_of_free) good ?_ ?_ con fr thin lower
  · intro t
    obtain ⟨reg,a,b,c,ab,ac,bc,eq,face,rim⟩ := S.cell_single t
    obtain ⟨ch,p⟩ := charts t ab ac bc eq
    refine ⟨reg,?_⟩
    rw [face,rim]
    exact ch.pl_face p
  · rintro L R dis th ⟨t,_,ne,sub,small⟩ verts ⟨rL,hL⟩ ⟨rR,hR⟩
    obtain ⟨reg,shared,res⟩ := S.cell_join dis th verts rL rR
    obtain ⟨legs,a,b,c,ab,ac,bc,eq,seam,tips⟩ := S.cell_seam _ t ne sub small
    obtain ⟨ch,p⟩ := charts t ab ac bc eq
    have j : Chart.Join legs a b c (S.cells L) (S.border L) (S.cells R) (S.border R)
        (S.border (L ∪ R)) := by
      exact ⟨(S.cells_inter dis verts).trans seam,by rwa [← seam],by rwa [← seam,← tips]⟩
    refine ⟨reg,?_⟩
    rw [S.cells_union,preimage_union]
    exact hL.glue_arc hR inj.injOn (ch.arcData j) (p.path legs)

end
end WeakSakuma.Terminal.Numbered

namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_disk (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W) :
    PLFace (D.linkProjection v) univ {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  obtain ⟨N⟩ := numbered (LinkLower.cover (linkFamily D.star v)) (fun i => i.property)
  obtain ⟨free,thin,lower⟩ := D.vertex_euler cf ad charts v bd hv N
  have dual := vertex_dual D.star v N (D.vertex_cofaces (D.pure cf ad charts) v)
    (D.vertex_connected cf ad charts v)
  have inj : Injective (D.linkProjection v) :=
    fun x y e => Subtype.ext (D.closedStar_inj cf ad v x.property.1 y.property.1 e)
  obtain ⟨all,rim⟩ := D.vertex_rim cf ad charts v bd hv N
  letI : DecidableEq (D.Neighbor v) := fun a b => Classical.propDecidable (a = b)
  have disk := N.pl_recognize_external (D.linkMark v) (D.linkProjection v) inj
    (fun t => D.vertex_chart cf ad v (N.T t)) dual free thin lower
  rwa [all,rim] at disk

end
end WeakSakuma.Presentation.Rise.Triangulation
end

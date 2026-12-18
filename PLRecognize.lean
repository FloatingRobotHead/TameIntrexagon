module
public import PLTriangle
public import PLGlue

/-!
# Piecewise linear recognition by splitting sets of triangles

Every cut in the piece induction has a seam on a single chart.
The projected parametrization of that chart supplies the side
formulas needed to glue two smaller piecewise linear disks.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Topology Simplicial
open scoped Classical
noncomputable section

variable {V X : Type} [TopologicalSpace X] [T2Space X] {U : V → Set X}
    (S : Numbered U) (mark : X → Set V)

theorem pl_recognize (q : X → R3) (inj : Injective q)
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
end

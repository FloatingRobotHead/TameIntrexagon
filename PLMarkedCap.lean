module
public import DiskMarked
public import FlatCap
public import PLRecognize

/-!
# A piecewise affine cap for a marked boundary

Apply disk recognition to the triangles filling the boundary cycle,
retaining the affine formulas in the ambient coordinates.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

theorem pl_cap (D : FlatLoop diskBoundary) {f : StandardDisk → R3} {v : D.V → R3}
    (cf : IsEmbedding f) (lin : ∀ x : ↥D.K.points, f (D.e x) = ∑ i, x.val i • v i) :
    ∃ U, PLFace f U (range diskBoundary) := by
  have em : IsClosedEmbedding diskBoundary :=
    boundary_emb.continuous.isClosedEmbedding boundary_emb.injective
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  have val := D.valence em
  have ne := D.curveEdges_nonempty N.sk N.v N.nerve val
  have degree := D.edge_degree N.sk N.v N.nerve val
  obtain ⟨A,rim,con,fr,th,lower⟩ :=
    N.sk.simple_cap N.tri N.dis N.nerve.distinct (D.exactness N) (D.thin N)
      (D.curveEdges N.sk N.v) ne degree (fun _ => D.simple_cycle N.sk N.v N.nerve em)
  refine ⟨D.mark ⁻¹' N.cells A,?_⟩
  rw [D.line_trace N em,← rim]
  exact N.pl_recognize D.mark f cf.injective (fun t => D.form_chart lin (N.T t)) con fr th lower

end
end WeakSakuma.FlatLoop
end

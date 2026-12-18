module
public import SimpleCap
public import FlatThin
public import FlatGraph
public import RecognizeDisk

/-!
# Capping a polygon marked on the source disk

The marked edges of the embedded circle form a simple cycle. A minimal
filling by triangles gives an embedded disk in the very same complex.
Prescribing the given parametrization changes only the source of the cap.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem line_trace (N : Numbered D.star) (em : IsClosedEmbedding γ) :
    range γ = D.mark ⁻¹' N.lines (D.curveEdges N.sk N.v) := by
  rw [D.edge_trace N.sk N.v N.nerve em]
  ext x
  simp only [mem_iUnion,mem_preimage,Numbered.lines,mem_setOf_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨D.mark_nonempty x,i,hi,fun v hv =>
      (N.ends i v).mpr (h v ((D.in_star_iff x v).mp hv))⟩
  rintro ⟨_,i,hi,h⟩
  exact ⟨i,hi,fun v hv => (N.ends i v).mp (h ((D.in_star_iff x v).mpr hv))⟩

theorem cap_support (N : Numbered D.star) (em : IsClosedEmbedding γ) :
    ∃ (A : Finset (Fin N.sk.f)) (f : StandardDisk → StandardDisk),
      IsClosedEmbedding f ∧ range f = D.mark ⁻¹' N.cells A ∧ ∀ s, f (diskBoundary s) = γ s := by
  have v := D.valence em
  have ne := D.curveEdges_nonempty N.sk N.v N.nerve v
  have degree := D.edge_degree N.sk N.v N.nerve v
  obtain ⟨A,rim,con,fr,th,lower⟩ :=
    N.sk.simple_cap N.tri N.dis N.nerve.distinct (D.exactness N) (D.thin N)
      (D.curveEdges N.sk N.v) ne degree (fun _ => D.simple_cycle N.sk N.v N.nerve em)
  have cap := N.recognize D.mark (fun t => D.star_chart (N.T t)) con fr th lower
  refine ⟨A,cap.prescribe em.isEmbedding ?_⟩
  rw [D.line_trace N em,← rim]

include D in
theorem cap (em : IsClosedEmbedding γ) :
    ∃ f : StandardDisk → StandardDisk, IsClosedEmbedding f ∧
      ∀ s, f (diskBoundary s) = γ s := by
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  obtain ⟨_,f,ef,_,bd⟩ := D.cap_support N em
  exact ⟨f,ef,bd⟩

end
end WeakSakuma.FlatLoop
end

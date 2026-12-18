module

public import PlanarOpen
public import LocalCrossing

/-!
# Interior of a filled source annulus

A closed embedded disk has relatively open interior in the source.
Only its rim can meet the original boundary. Applying this to the
disk furnished by splicing the cap removes two topological obligations
from the construction of a source annulus.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

/-- The image of a disk with its rim deleted is open in the ambient plane. -/
theorem embedded_disk_inside {E : StandardDisk → StandardDisk} (e : IsEmbedding E) :
    IsOpen (range E \ range (E ∘ diskBoundary)) ∧
      ∀ s, diskBoundary s ∉ range E \ range (E ∘ diskBoundary) := by
  let B := {x : StandardDisk | ‖x.val‖ < 1}
  have eq : range E \ range (E ∘ diskBoundary) = E '' B := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,rfl⟩,hz⟩
      rcases disk_cases z with ⟨s,rfl⟩ | h
      · exact (hz ⟨s,rfl⟩).elim
      exact ⟨z,h,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨⟨z,rfl⟩,?_⟩
      rintro ⟨s,hs⟩
      exact no_edge hz s (e.injective hs)
  rw [eq]
  let h := _root_.Complex.equivRealProdCLM.toHomeomorph
  let j : StandardDisk → ℝ × ℝ := h ∘ Subtype.val
  have ej : IsEmbedding j := h.isEmbedding.comp IsEmbedding.subtypeVal
  have eqB : j '' B = h '' Metric.ball (0 : ℂ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.val,by simpa [Metric.mem_ball] using (show ‖x.val‖ < 1 from hx),rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨⟨z,Metric.ball_subset_closedBall hz⟩,by simpa [B,Metric.mem_ball] using hz,rfl⟩
  have opB : IsOpen (j '' B) := eqB.symm ▸ h.isOpenMap _ Metric.isOpen_ball
  letI : Nonempty StandardDisk := ⟨diskBoundary 0⟩
  let g := j ∘ E ∘ invFun j
  have hj (y) : g (j y) = j (E y) := congrArg (j ∘ E) (leftInverse_invFun ej.injective y)
  have cg : ContinuousOn g (j '' B) := by
    apply ej.isInducing.continuousOn_image_iff.mpr
    rw [show g ∘ j = j ∘ E from funext hj]
    exact (ej.continuous.comp e.continuous).continuousOn
  have ig : InjOn g (j '' B) := by
    rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ k
    rw [hj,hj] at k
    exact congrArg j (e.injective (ej.injective k))
  have og : IsOpen (g '' (j '' B)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact plane_interior (opB.mem_nhds hz) cg ig
  have im : g '' (j '' B) = h '' (Subtype.val '' (E '' B)) := by
    simp only [image_image,hj]
    rfl
  rw [im] at og
  have ov : IsOpen (Subtype.val '' (E '' B)) := by
    simpa only [preimage_image_eq _ h.injective] using og.preimage h.continuous
  constructor
  · simpa only [preimage_image_eq _ Subtype.val_injective] using
      ov.preimage (show Continuous (Subtype.val : StandardDisk → ℂ) from continuous_subtype_val)
  intro s hs
  have sub : Subtype.val '' (E '' B) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hs' := interior_maximal sub ov (mem_image_of_mem Subtype.val hs)
  rw [interior_closedBall',Metric.mem_ball,dist_zero_right,diskBoundary,diskPoint_norm] at hs'
  simp at hs'

namespace OneBand

/-- Splice a cap and an annulus along the inner rim, checking boundary
avoidance only on the outer rim. -/
def attach {γ : T → StandardDisk} (band : T × I → StandardDisk)
    (emb : IsEmbedding band) (center : range (fun s => band (s,halfLevel)) = range γ)
    (cap : StandardDisk → StandardDisk) (disk : IsEmbedding cap)
    (seam : range (fun s => band (s,1)) = range (cap ∘ diskBoundary))
    (clean : ∀ z, ‖z.val‖ < 1 → cap z ∉ range band)
    (outer : ∀ s, diskBoundary s ∉ range (fun t => band (t,0))) : OneBand γ := by
  have inside : IsOpen ((range band ∪ range cap) \ range (fun s => band (s,0))) ∧
      ∀ s, diskBoundary s ∉ range band ∪ range cap := by
    obtain ⟨E,e,bd,im⟩ := splice_cap emb disk seam clean
    have h := embedded_disk_inside e.isEmbedding
    rw [im,show E ∘ diskBoundary = fun s => band (s,0) from funext bd] at h
    exact ⟨h.1,fun s hs => h.2 s ⟨hs,outer s⟩⟩
  exact ⟨band,emb,center,cap,disk,seam,clean,inside.1,inside.2⟩

end OneBand
end
end WeakSakuma

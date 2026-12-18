module

public import StrongAnchorPatch

@[expose] public section

/-!
# Compact, disjoint sets of marked bases

Two section labels at the same marked base first agree on their plane.
Their two intervals then agree because each pair of components has a
common point. The reference test for the label list may be different
from the test on which the bases are separated.
-/
namespace Tame.Ray.Box
open Set
noncomputable section
variable {K : Knot} {D D₀ : ConeTest K} {q r : SectionLabel}

theorem labelFrames_closed (hq : q ∈ strongLabels D₀) : IsClosed (labelFrames q) := by
  have c := listed_closed hq.1
  have a := hq.2.1.isClosed c
  have b := hq.2.2.1.isClosed c
  exact (a.preimage (continuous_apply 0)).inter ((a.preimage (continuous_apply 1)).inter
    ((b.preimage (continuous_apply 2)).inter (b.preimage (continuous_apply 3))))

theorem Marked.labels_compact (_h : Marked D) (hq : q ∈ strongLabels D₀) :
    IsCompact (D.B ∩ labelFrames q) :=
  D.bcompact.inter_right (labelFrames_closed hq)

theorem Marked.labels_disjoint (h : Marked D) (hq : q ∈ strongLabels D₀)
    (hr : r ∈ strongLabels D₀) (ne : q ≠ r) :
    Disjoint (D.B ∩ labelFrames q) (D.B ∩ labelFrames r) := by
  have plane {v : FourPoints} {p : SectionLabel} (hp : p ∈ strongLabels D₀)
      (hv : v ∈ labelFrames p) : v ∈ InPlane p.1 := by
    intro j
    fin_cases j
    · exact hp.2.1.on_plane hv.1
    · exact hp.2.1.on_plane hv.2.1
    · exact hp.2.2.1.on_plane hv.2.2.1
    exact hp.2.2.1.on_plane hv.2.2.2
  rcases q with ⟨P,I,J⟩
  rcases r with ⟨Q,I',J'⟩
  refine disjoint_left.mpr ?_
  rintro v ⟨hv,pv⟩ ⟨_,qv⟩
  have eq : P = Q := h.unique_plane hq.1 hr.1 hv (plane hq pv) (plane hr qv)
  subst Q
  have ei : I = I' := by_contra fun bad => hq.2.1.outside hr.2.1 bad pv.1 qv.1
  have ej : J = J' := by_contra fun bad => hq.2.2.1.outside hr.2.2.1 bad pv.2.2.1 qv.2.2.1
  exact ne (by rw [ei,ej])

theorem Marked.label_family {ι : Type*} (h : Marked D) (q : ι → SectionLabel)
    (inj : Function.Injective q) (ok : ∀ i, q i ∈ strongLabels D₀) :
    (∀ i, IsCompact (D.B ∩ labelFrames (q i))) ∧
    Pairwise (fun i j => Disjoint (D.B ∩ labelFrames (q i)) (D.B ∩ labelFrames (q j))) :=
  ⟨fun i => h.labels_compact (ok i),fun i j ne => h.labels_disjoint (ok i) (ok j) (inj.ne ne)⟩

theorem Marked.label_subtype (h : Marked D) {s : Set SectionLabel} (sub : s ⊆ strongLabels D₀) :
    (∀ i : s, IsCompact (D.B ∩ labelFrames i.val)) ∧
    Pairwise (fun i j : s => Disjoint (D.B ∩ labelFrames i.val) (D.B ∩ labelFrames j.val)) :=
  h.label_family Subtype.val Subtype.val_injective (fun i => sub i.property)

theorem Marked.label_pins (h : Marked D) {T : ℕ → PairLevel} {R : ℕ → ConeTest K}
    {s : Set SectionLabel} (pins : ∀ q ∈ s, ∃ b, PinnedCone T R q.1 q.2.1 q.2.2 b) :
    (∀ i : s, IsCompact (D.B ∩ labelFrames i.val)) ∧
    Pairwise (fun i j : s => Disjoint (D.B ∩ labelFrames i.val) (D.B ∩ labelFrames j.val)) :=
  h.label_subtype (D₀ := R 0) fun q hq => (pins q hq).choose_spec.strongLabel 0

end
end Tame.Ray.Box

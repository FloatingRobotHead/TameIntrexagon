module

public import LocalCrossing

/-!
# Keeping track of the support of the resolved disk

The final disk lies on the retained parts of the old disk and the new
joining strips. This lets later arguments control its image without
putting any regularity condition on the reparametrizations used in gluing.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Crossing
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X}
    {U S : Set X} {C : T → X}

theorem SurgeryData.resolve_in (G : SurgeryData C U)
    (old : ∀ v, G.Patch v ⊆ S) (strips : ∀ a, range (G.strip a) ⊆ S) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U) ∧ range d ⊆ S := by
  obtain ⟨d,ed,bd,im⟩ := G.root_fresh.cap
  have edge (s) := (bd s).trans (G.boundary s)
  refine ⟨d,ed,edge,?_,?_⟩
  · intro z hz
    obtain ⟨v,_,h⟩ := im (mem_range_self z)
    rcases h with p|p
    · rcases G.allowed v _ p with ⟨s,eq⟩|m
      · exact (no_edge hz s (ed.injective ((edge s).trans eq))).elim
      exact m
    obtain ⟨a,h⟩ := mem_iUnion.mp p
    exact G.safe ⟨v,a⟩ h
  intro x hx
  obtain ⟨v,_,h⟩ := im hx
  rcases h with old'|other
  · exact old v old'
  obtain ⟨a,ha⟩ := mem_iUnion.mp other
  exact strips ⟨v,a⟩ ha

theorem PairedData.resolve_in (G : PairedData C U)
    (old : ∀ v, range (G.f v) ⊆ S) (strips : ∀ i s t, G.chart i (s,lo t,hi t) ∈ S) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U) ∧ range d ⊆ S := by
  apply G.surgery.resolve_in
  · rintro v _ ⟨z,_,rfl⟩
    exact old v (mem_range_self z)
  rintro a _ ⟨⟨s,t⟩,rfl⟩
  exact strips a (G.twistAt a s) t

theorem BandProjection.resolve_in (G : BandProjection f U) (cf : Continuous f)
    (two : AtMostTwo f) (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U)
    (old : range f ⊆ S) (strips : ∀ i s t, G.chart i (s,lo t,hi t) ∈ S) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U) ∧ range d ⊆ S := by
  apply (G.projected.pairedData cf two bd prop).resolve_in
  · rintro i _ ⟨z,rfl⟩
    exact old (mem_range_self (G.projected.piece i z))
  exact fun a => strips (G.A.labels a)

end
end WeakSakuma
end

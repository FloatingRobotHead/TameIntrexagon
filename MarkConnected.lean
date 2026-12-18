module
public import Sakuma

/-!
# The distinguished lift of the slope

At the marked curve the tower projection is locally injective. Since the
slope is embedded, all sufficiently nearby points above the slope already
belong to that curve. Thus a connected set above the slope which meets the
marked curve lies entirely in it.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Function Filter Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

/-- The distinguished lift is relatively open in the full inverse image
of the slope. -/
theorem open_mark (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m)) :
    range H.curve ⊆ interior {x | P.e (H.r.q x) ∈ range (slope F m) → x ∈ range H.curve} := by
  have rim : ∀ t, P.e (H.r.q (H.curve t)) = slope F m t :=
    fun t => (H.down_disk _).trans (h.boundary t)
  rintro _ ⟨s,rfl⟩
  obtain ⟨e,hs,eq⟩ := H.locally (H.curve s) ⟨diskBoundary s,rfl⟩
  obtain ⟨U,op,eu⟩ := em.isEmbedding.isInducing.isOpen_iff.mp
    (e.open_source.preimage (H.embedded h em).continuous)
  have us : P.e (H.r.q (H.curve s)) ∈ U := by
    rw [rim]
    exact show s ∈ (slope F m) ⁻¹' U from eu.symm ▸ hs
  apply mem_interior_iff_mem_nhds.mpr
  have un := (op.preimage (P.emb.continuous.comp H.r.cont)).mem_nhds
    (x := H.curve s) us
  filter_upwards [e.open_source.mem_nhds hs,un] with x hx ux
  rintro ⟨t,et⟩
  have ht : t ∈ (slope F m) ⁻¹' U := show slope F m t ∈ U from et.symm ▸ ux
  rw [eu] at ht
  refine ⟨t,e.injOn ht hx ?_⟩
  rw [← eq]
  exact P.emb.injective ((rim t).trans et)

theorem connected_mark (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    {S : Set H.B.X} (conn : IsPreconnected S) (meets : (S ∩ range H.curve).Nonempty)
    (maps : MapsTo (P.e ∘ H.r.q) S (range (slope F m))) : S ⊆ range H.curve := by
  let U := {x | P.e (H.r.q x) ∈ range (slope F m) → x ∈ range H.curve}
  have sub : range H.curve ⊆ interior U := H.open_mark h em
  have cover : S ⊆ interior U ∪ (range H.curve)ᶜ := by
    intro x _
    exact (Classical.em (x ∈ range H.curve)).imp_left (fun h => sub h)
  intro x hx
  by_contra no
  obtain ⟨y,hy,hu,hv⟩ := conn _ _ isOpen_interior (H.embedded h em).isClosed_range.isOpen_compl
    cover (meets.mono (inter_subset_inter_right _ sub)) ⟨x,hx,no⟩
  exact hv (interior_subset hu (maps hy))

end
end WeakSakuma.Presentation.Rise
end

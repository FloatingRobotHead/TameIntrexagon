module

public import Exterior

/-!
# Euclidean coordinates on the open part of every tower level

The chart map is the actual composite projection into three-space.
Consequently any two such charts on the same level agree wherever
both are defined. The same statement holds in a connected cover.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial Metric Function
noncomputable section

variable {F : Domain → R3} {R : ℝ}

theorem tube_closure : closure OpenTube = Tube := by
  have h : OpenTube = (univ : Set T) ×ˢ ball (0 : ℝ × ℝ) 1 := by
    ext x
    simp [OpenTube,mem_ball]
  rw [h,closure_prod_eq,closure_univ,closure_ball _ one_ne_zero]
  ext x
  simp [Tube,mem_closedBall]

/-- The chosen open part is exactly the ambient interior, including
when the exterior has no points. -/
theorem interior_exterior (cf : Continuous F) (R : ℝ) :
    interior (exterior F R) = inside F R := by
  have ht : closure (F '' OpenTube) = F '' Tube := by
    refine Set.Subset.antisymm (closure_minimal (image_mono ?_) (compact_tube.image cf).isClosed) ?_
    · exact fun p h => (show ‖p.2‖ < 1 from h).le
    rw [← tube_closure]
    exact image_closure_subset_closure_image cf
  change interior (closedBall (0:R3) R ∩ (F '' OpenTube)ᶜ) = _
  rw [interior_inter,interior_closedBall',interior_compl,ht]
  rfl

namespace Presentation

variable (P : Presentation F R) {X : Type} [TopologicalSpace X]

theorem euclidean (cf : Continuous F) : IsLocalHomeomorphOn P.e P.openPart := by
  intro x hx
  let e := P.emb.toHomeomorph
  have mem : (e x).val ∈ interior (range P.e) := by
    change P.e x ∈ interior (range P.e)
    rw [P.image,interior_exterior cf]
    exact hx
  have sec (y) : P.e (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have loc : IsLocallyInjective P.e :=
    fun _ => ⟨univ,isOpen_univ,mem_univ _,P.emb.injective.injOn⟩
  have h := chart_at_section P.emb.continuous loc e.symm.continuous sec (e x) mem
  rw [e.symm_apply_apply] at h
  exact h

/-- Uniform coordinates downstairs, with precisely the domain where
the projection can be used as a chart. -/
theorem local_projection (cf : Continuous F) (q : X → ↥P.K.points) :
    IsLocalHomeomorphOn (P.e ∘ q) (regularPart q P.openPart) :=
  (P.euclidean cf).comp (fun _ h => h.2) (fun _ h => h.1)

theorem local_projection_iff (cf : Continuous F) (q : X → ↥P.K.points) (S : Set X) :
    IsLocalHomeomorphOn (P.e ∘ q) S ↔ S ⊆ regularPart q P.openPart := by
  refine ⟨fun h => ?_,(P.local_projection cf q).mono⟩
  have mem : MapsTo q S P.openPart := by
    intro x hx
    obtain ⟨c,src,eq⟩ := h x hx
    have sub : c.target ⊆ range P.e := by
      intro y hy
      exact ⟨q (c.symm y),(congrFun eq _).trans (c.right_inv hy)⟩
    change (P.e ∘ q) x ∈ inside F R
    rw [← interior_exterior cf,← P.image,eq]
    exact interior_maximal sub c.open_target (c.map_source src)
  have loc : IsLocalHomeomorphOn q S :=
    h.of_comp_left ((P.euclidean cf).mono mem.image_subset)
      (fun _ hx => P.emb.isInducing.continuousAt_iff.mpr (h.continuousAt hx))
  exact fun x hx => ⟨mem hx,loc x hx⟩

/-- Coordinates in a full covering space have precisely the preimage
of the regular part as their domain. -/
theorem local_cover_iff (cf : Continuous F) (q : X → ↥P.K.points) (p : ConnectedCover X)
    (S : Set p.E) :
    IsLocalHomeomorphOn ((P.e ∘ q) ∘ p.q) S ↔ S ⊆ p.q ⁻¹' regularPart q P.openPart := by
  have hp : IsLocalHomeomorphOn p.q S := fun x _ => p.cov.isLocalHomeomorph x
  constructor
  · intro h
    have sub := (P.local_projection_iff cf q _).mp (h.of_comp_right hp)
    exact fun x hx => sub ⟨x,hx,rfl⟩
  exact fun sub => (P.local_projection cf q).comp hp (fun _ h => sub h)

theorem local_cover (cf : Continuous F) (q : X → ↥P.K.points) (p : ConnectedCover X) :
    IsLocalHomeomorphOn ((P.e ∘ q) ∘ p.q) (p.q ⁻¹' regularPart q P.openPart) :=
  (P.local_cover_iff cf q p _).mpr subset_rfl

end Presentation
end
end WeakSakuma
end

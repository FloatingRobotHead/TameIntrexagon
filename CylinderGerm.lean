module

public import CylinderLift

@[expose] public section

/-! Realize a given local lift by a global one. -/
namespace Tame.Cylinder
open Filter Topology Set

theorem cover_locally_injective : IsLocallyInjective cover := by
  intro x
  have h := (AddCircle.isLocalHomeomorph_coe (1:ℝ)).isLocallyInjective
  obtain ⟨u,ou,hu,iu⟩ := h x.1.1
  obtain ⟨v,ov,hv,iv⟩ := h x.1.2
  refine ⟨(u ×ˢ v) ×ˢ univ,(ou.prod ov).prod isOpen_univ,⟨⟨hu,hv⟩,mem_univ _⟩,?_⟩
  intro a ha b hb e
  exact Prod.ext (Prod.ext
    (iu ha.1.1 hb.1.1 (congrArg (fun y : Base => y.1.1) e))
    (iv ha.1.2 hb.1.2 (congrArg (fun y : Base => y.1.2) e)))
    (congrArg (fun y : Base => y.2) e)

theorem lift_germ (H : Base ≃ₜ Base) (h : Total ≃ₜ Total) (p : Total)
    (hp : ∀ᶠ x in 𝓝 p, cover (h x) = H (cover x)) :
    ∃ G : Total ≃ₜ Total, (∀ x, cover (G x) = H (cover x)) ∧
      ∀ᶠ x in 𝓝 p, G x = h x := by
  obtain ⟨G,e,hG⟩ := lift_at H p (h p) hp.self_of_nhds
  obtain ⟨u,ou,hu,iu⟩ := cover_locally_injective (h p)
  have gu : G p ∈ u := e.symm ▸ hu
  refine ⟨G,hG,?_⟩
  filter_upwards [hp, G.continuous.continuousAt.preimage_mem_nhds (ou.mem_nhds gu),
    h.continuous.continuousAt.preimage_mem_nhds (ou.mem_nhds hu)] with x hx gx ux
  exact iu gx ux ((hG x).trans hx.symm)

end Tame.Cylinder

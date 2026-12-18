module

public import PlaneDependent
public import SeparatorFrontier
public import PlaneNonlift
public import PlaneLift

@[expose] public section

/-! The number of complementary path components of a plane compactum,
truncated at three, is intrinsic to its topology. We use real lifts and
integer relations between circle coordinates. -/
namespace Tame
open Set
noncomputable section
local notation "P" => ℝ × ℝ
local notation "𝕋" => AddCircle (1 : ℝ)

variable {K D : Set P} {a b : P}

theorem plane_separation_transport (cp : IsCompact K) (cd : IsCompact D)
    (ha : a ∉ K) (hb : b ∉ K) (sep : ¬JoinedIn Kᶜ a b) (e : K ≃ₜ D) :
    ∃ c d : P, c ∉ D ∧ d ∉ D ∧ ¬JoinedIn Dᶜ c d := by
  by_contra! conn
  obtain ⟨f,nf⟩ := plane_nonlift cp ha hb sep
  obtain ⟨g,hg⟩ := plane_lift_of_nonseparating cd
    (fun x hx y hy => conn x y hx hy) (f.comp ⟨e.symm,e.symm.continuous⟩)
  refine nf ⟨g.comp ⟨e,e.continuous⟩,fun x => ?_⟩
  have k : (g (e x) : 𝕋) = f (e.symm (e x)) := hg (e x)
  rw [e.symm_apply_apply] at k
  exact k

theorem plane_two_transport_of_dependence (cp : IsCompact K) (cd : IsCompact D)
    (ha : a ∉ K) (hb : b ∉ K) (sep : ¬JoinedIn Kᶜ a b)
    (dep : ∀ f g : C(K,𝕋), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      ∃ h : C(K,ℝ), ∀ x, (h x : 𝕋) = m • f x + n • g x)
    (e : K ≃ₜ D) :
    ∃ c d : P, c ∉ D ∧ d ∉ D ∧ ¬JoinedIn Dᶜ c d ∧
      ∀ z ∉ D, JoinedIn Dᶜ c z ∨ JoinedIn Dᶜ d z := by
  obtain ⟨c,d,hc,hd,cut⟩ := plane_separation_transport cp cd ha hb sep e
  refine ⟨c,d,hc,hd,cut,fun z hz => ?_⟩
  by_contra! pair
  obtain ⟨f,g,ind⟩ := plane_independent cd hc hd hz cut pair.1 pair.2
  obtain ⟨m,n,ne,h,eh⟩ := dep (f.comp ⟨e,e.continuous⟩) (g.comp ⟨e,e.continuous⟩)
  have zero := ind m n ⟨h.comp ⟨e.symm,e.symm.continuous⟩,by
    intro x
    have k : (h (e.symm x) : 𝕋) = m • f (e (e.symm x)) + n • g (e (e.symm x)) := eh _
    rw [e.apply_symm_apply] at k
    exact k⟩
  exact ne.elim (fun v => v zero.1) (fun v => v zero.2)

/-- Every proper closed subset remains nonseparating after reembedding. -/
theorem plane_minimal_transport (cp : IsCompact K) (cd : IsCompact D)
    (ha : a ∉ K) (sep : ¬JoinedIn Kᶜ a b)
    (min : ∀ E ⊂ K, IsClosed E → JoinedIn Eᶜ a b)
    (conn : ∀ z ∉ K, JoinedIn Kᶜ a z ∨ JoinedIn Kᶜ b z)
    (e : K ≃ₜ D) {c d : P} (hc : c ∉ D) (hd : d ∉ D) :
    ∀ E ⊂ D, IsClosed E → JoinedIn Eᶜ c d := by
  intro E lt cl
  by_contra cut
  have ce := cd.of_isClosed_subset cl lt.1
  letI : CompactSpace E := isCompact_iff_compactSpace.mp ce
  let f (x : E) : P := (e.symm (inclusion lt.1 x)).val
  have cf : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_inclusion lt.1))
  have inj : Function.Injective f :=
    Subtype.val_injective.comp (e.symm.injective.comp (inclusion_injective lt.1))
  have sub : range f ⊂ K := by
    refine ⟨range_subset_iff.mpr (fun x => (e.symm (inclusion lt.1 x)).property),?_⟩
    intro s
    apply lt.2
    intro x hx
    let y : D := ⟨x,hx⟩
    obtain ⟨z,ez⟩ := s (e.symm y).property
    have eq : inclusion lt.1 z = y := e.symm.injective (Subtype.ext ez)
    exact (show z.val = x from congrArg Subtype.val eq) ▸ z.property
  have cr := isCompact_range cf
  obtain ⟨u,v,hu,hv,no⟩ := plane_separation_transport ce cr
    (fun h => hc (lt.1 h)) (fun h => hd (lt.1 h)) cut (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph
  exact no ((proper_nonseparating cp.isClosed ha sep min conn sub cr.isClosed).joinedIn u hu v hv)

theorem plane_two_transport (cp : IsCompact K) (cd : IsCompact D)
    (ha : a ∉ K) (hb : b ∉ K) (sep : ¬JoinedIn Kᶜ a b)
    (conn : ∀ z ∉ K, JoinedIn Kᶜ a z ∨ JoinedIn Kᶜ b z)
    (e : K ≃ₜ D) :
    ∃ c d : P, c ∉ D ∧ d ∉ D ∧ ¬JoinedIn Dᶜ c d ∧
      ∀ z ∉ D, JoinedIn Dᶜ c z ∨ JoinedIn Dᶜ d z :=
  plane_two_transport_of_dependence cp cd ha hb sep (plane_dependent cp ha hb sep conn) e

end
end Tame

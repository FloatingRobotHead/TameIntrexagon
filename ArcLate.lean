module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Contacts on moving intervals

A strict condition valid locally at each point of a limiting interval
holds eventually on the whole moving interval. This includes the case
where the limiting interval has just one point.
-/
namespace Tame.Arc
open Set Filter Topology

theorem eventually_on_uIcc {ι : Type*} {L : Filter ι} {r s : ι → ℝ} {r₀ s₀ : ℝ}
    (cr : Tendsto r L (𝓝 r₀)) (cs : Tendsto s L (𝓝 s₀))
    {P : ι → ℝ → Prop} (h : ∀ t ∈ uIcc r₀ s₀, ∀ᶠ p : ι × ℝ in L ×ˢ 𝓝 t, P p.1 p.2) :
    ∀ᶠ i in L, ∀ t ∈ uIcc (r i) (s i), P i t := by
  have near : {p : ι × ℝ | P p.1 p.2} ∈ L ×ˢ 𝓝ˢ (uIcc r₀ s₀) :=
    isCompact_uIcc.mem_prod_nhdsSet_of_forall h
  obtain ⟨I,hI,U,hU,sub⟩ := mem_prod_iff.mp near
  have hR := tendsto_smallSets_iff.mp (cr.uIcc tendsto_const_nhds) U
    (nhds_le_nhdsSet left_mem_uIcc hU)
  have hS := tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc cs) U
    (nhds_le_nhdsSet right_mem_uIcc hU)
  filter_upwards [hI,hR,hS] with i hi hr hs t ht
  apply sub (show (i,t) ∈ I ×ˢ U from ⟨hi,?_⟩)
  exact (union_subset hr (union_subset (subset_of_mem_nhdsSet hU) hs))
    ((uIcc_subset_uIcc_union_uIcc (b := r₀)).trans
      (union_subset_union_right _ uIcc_subset_uIcc_union_uIcc) ht)

/-- Strict station bounds at all limiting contacts suffice for every
contact at every late index. There is no bound on the number of contacts. -/
theorem late_contacts {r s m : ℕ → ℝ} {r₀ s₀ m₀ : ℝ}
    {x f : ℕ → ℝ → ℝ} {x₀ f₀ : ℝ → ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (cm : Tendsto m atTop (𝓝 m₀))
    (cx : ∀ t : ℝ, Tendsto (fun p : ℕ × ℝ => x p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (cf : ∀ t : ℝ, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (f₀ t)))
    (ok : ∀ z ∈ uIcc r₀ s₀, x₀ z = 0 → 0 < f₀ z ∧ f₀ z < m₀) :
    ∀ᶠ i in atTop, ∀ z ∈ uIcc (r i) (s i), x i z = 0 → 0 < f i z ∧ f i z < m i := by
  apply eventually_on_uIcc cr cs
  intro z hz
  by_cases zero : x₀ z = 0
  · obtain ⟨lo,hi⟩ := ok z hz zero
    exact (((cf z).eventually_const_lt lo).and
      ((cf z).eventually_lt (cm.comp tendsto_fst) hi)).mono fun _ h _ => h
  exact ((cx z).eventually_ne zero).mono fun _ h e => (h e).elim

end Tame.Arc

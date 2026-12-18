module

public import CylinderInterleave
public import CylinderEndpoint

@[expose] public section

/-! Localizing the homeomorphism problem to two interleaved torus shells.
Only the charts themselves need regular patches, separately. There is
no regularity hypothesis on the transition between the two charts. -/
namespace Tame.Cylinder
open Set Filter Topology
noncomputable section

abbrev Torus := AddCircle (1:ℝ) × AddCircle (1:ℝ)
def strip := band Torus 0 1

/-- On a dense open subset of the shell one can undo its coordinates
locally by ambient coordinate changes known to preserve the unknot. -/
def ChartPatches (s : Base → Space) : Prop :=
  ∀ V : Set Space, IsOpen V → V.Nonempty → V ⊆ s '' strip →
    ∃ (W : Set Space) (A : Space ≃ₜ Space), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      PreservesRound A ∧ ∀ x ∈ W, s (project (A x)) = x

structure Interleaved (s t : Base → Space) : Prop where
  s₀ : ∀ u, s (u,0) ∉ t '' strip
  t₀ : ∀ u, t (u,0) ∈ s '' strip
  s₁ : ∀ u, s (u,1) ∈ t '' strip
  t₁ : ∀ u, t (u,1) ∉ s '' strip
  apart : ∀ u v, s (u,1) ≠ t (v,0)

private theorem overlap_interior {s t : Base → Space} (hs : IsOpenEmbedding s)
    (ht : IsOpenEmbedding t) (i : Interleaved s t) :
    (interior (s '' strip) ∩ interior (t '' strip)).Nonempty := by
  let O := {p : Base | 0 < p.2 ∧ p.2 < 1}
  have op : IsOpen O := by
    change IsOpen ({p : Base | 0 < p.2} ∩ {p : Base | p.2 < 1})
    exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have sub : O ⊆ strip := fun _ h => ⟨h.1.le,h.2.le⟩
  have o : t (0,0) ∈ interior (s '' strip) := by
    obtain ⟨⟨u,r⟩,⟨hr,hr'⟩,e⟩ := i.t₀ 0
    change 0 ≤ r at hr
    change r ≤ 1 at hr'
    apply interior_maximal (image_mono sub) (hs.isOpenMap O op)
    refine ⟨(u,r),⟨hr.lt_of_ne ?_,hr'.lt_of_ne ?_⟩,e⟩
    · intro eq
      subst r
      exact i.s₀ u ⟨(0,0),⟨le_rfl,zero_le_one⟩,e.symm⟩
    · intro eq
      subst r
      exact i.apart u 0 e
  have c : Continuous (fun z : ℝ => t (0,z)) := ht.continuous.comp (continuous_const.prodMk continuous_id)
  have mem : ∀ᶠ z in 𝓝[>] (0:ℝ), t (0,z) ∈ interior (s '' strip) :=
    (c.continuousWithinAt).eventually (isOpen_interior.eventually_mem o)
  have pos : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  have lt : ∀ᶠ z in 𝓝[>] (0:ℝ), z < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨z,hz,h0,h1⟩ := (mem.and (pos.and lt)).exists
  exact ⟨t (0,z),hz,interior_maximal (image_mono sub) (ht.isOpenMap O op)
    ⟨(0,z),⟨h0,h1⟩,rfl⟩⟩

theorem patch_of_interleaved (H : Space ≃ₜ Space) (s t : Base → Space)
    (hs : IsOpenEmbedding s) (ht : IsOpenEmbedding t)
    (ps : ChartPatches s) (pt : ChartPatches t) (i : Interleaved (H ∘ s) t) :
    CylinderPatch H := by
  have oh := H.isOpenEmbedding.comp hs
  obtain ⟨G,g,_,B,b⟩ := extend_open_overlap (H ∘ s) t oh ht i.s₀ i.t₀ i.s₁ i.t₁ i.apart
  let V := interior ((H ∘ s) '' strip) ∩ interior (t '' strip)
  have op : IsOpen V := isOpen_interior.inter isOpen_interior
  have ne : V.Nonempty := overlap_interior oh ht i
  obtain ⟨W,D,ow,nw,sw,d,wd⟩ := pt V op ne (fun _ h => interior_subset h.2)
  have sub : H ⁻¹' W ⊆ s '' strip := by
    intro x hx
    obtain ⟨p,hp,e⟩ := interior_subset (sw hx).1
    exact ⟨p,hp,H.injective e⟩
  obtain ⟨U,A,ou,⟨p,hp⟩,su,a,ua⟩ := ps (H ⁻¹' W) (ow.preimage H.continuous)
    (nw.preimage H.surjective) sub
  refine ⟨A,D,G,B,p,a,d,b,?_⟩
  filter_upwards [ou.mem_nhds hp] with x hx
  have ax := ua x hx
  have dx := wd (H x) (su hx)
  obtain ⟨y,hy,ey⟩ := sub (su hx)
  obtain ⟨z,hz,ez⟩ := interior_subset (sw (su hx)).2
  exact (g _ ((hs.injective (ey.trans ax.symm)) ▸ hy)
    _ ((ht.injective (ez.trans dx.symm)) ▸ hz)
    ((congrArg H ax).trans dx.symm)).symm

def HasShells (H : Space ≃ₜ Space) : Prop :=
  ∃ s t : Base → Space, IsOpenEmbedding s ∧ IsOpenEmbedding t ∧
    ChartPatches s ∧ ChartPatches t ∧ Interleaved (H ∘ s) t

theorem HasShells.preserves {H : Space ≃ₜ Space} (e : HasShells H) : PreservesRound H := by
  obtain ⟨s,t,hs,ht,ps,pt,i⟩ := e
  exact (patch_of_interleaved H s t hs ht ps pt i).preserves

theorem main_of_shells (hyp : ∀ (H : Space ≃ₜ Space) (K : Knot),
    H '' roundCircle = range K.curve → ¬ HasTrefoilHexagon K → HasShells H) :
    MainClaim := by
  apply main_iff_round_images.mpr
  intro H K e no
  rw [← e]
  exact (hyp H K e no).preserves

end
end Tame.Cylinder

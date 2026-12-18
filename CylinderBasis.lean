module

public import CylinderShell
public import PlaneRadial

@[expose] public section

/-! A common compact set with two bases of ordinary torus neighborhoods
suffices. The two bases need not have matching parametrizations, shapes,
or rates of convergence. -/
namespace Tame.Cylinder
open Set Topology
noncomputable section

def Shell (s : Base → Space) (U V : Set Space) : Prop :=
  s '' strip = U \ interior V ∧ (∀ u, s (u,0) ∈ U \ interior U) ∧
    (∀ u, s (u,1) ∈ V \ interior V)

theorem Shell.map {s : Base → Space} {U V : Set Space} (e : Shell s U V)
    (H : Space ≃ₜ Space) : Shell (H ∘ s) (H '' U) (H '' V) := by
  have send (A B : Set Space) : H '' (A \ interior B) = H '' A \ interior (H '' B) := by
    rw [Set.image_diff H.injective,H.image_interior]
  refine ⟨by rw [image_comp,e.1,send],fun u => ?_,fun u => ?_⟩
  · rw [← send]
    exact mem_image_of_mem _ (e.2.1 u)
  · rw [← send]
    exact mem_image_of_mem _ (e.2.2 u)

theorem interleaved_of_shells {s t : Base → Space} {A B C D : Set Space}
    (es : Shell s A C) (et : Shell t B D)
    (ab : B ⊆ interior A) (bc : C ⊆ interior B) (cd : D ⊆ interior C) :
    Interleaved s t := by
  constructor
  · intro u h
    rw [et.1] at h
    exact (es.2.1 u).2 (ab h.1)
  · intro u
    rw [es.1]
    exact ⟨interior_subset (ab (et.2.1 u).1),
      fun h => (et.2.1 u).2 (bc (interior_subset h))⟩
  · intro u
    rw [et.1]
    exact ⟨interior_subset (bc (es.2.2 u).1),
      fun h => (es.2.2 u).2 (cd (interior_subset h))⟩
  · intro u h
    rw [es.1] at h
    exact h.2 (cd (et.2.2 u).1)
  · intro u v eq
    exact (et.2.1 v).2 (eq ▸ bc (es.2.2 u).1)

/-- A basis of neighborhoods with parametrized torus shells between
each nested pair. Only open shell parametrizations are required. -/
def TorusBasis (L : Set Space) : Prop :=
  ∃ B : Set (Set Space),
    (∀ U : Set Space, IsOpen U → L ⊆ U → ∃ V ∈ B, L ⊆ interior V ∧ V ⊆ U) ∧
    ∀ U ∈ B, ∀ V ∈ B, V ⊆ interior U →
      ∃ s : Base → Space, IsOpenEmbedding s ∧ ChartPatches s ∧ Shell s U V

theorem shells_of_bases (H : Space ≃ₜ Space) {L : Set Space}
    (src : TorusBasis L) (tgt : TorusBasis (H '' L)) : HasShells H := by
  obtain ⟨P,p,sp⟩ := src
  obtain ⟨Q,q,sq⟩ := tgt
  obtain ⟨A,pa,la,-⟩ := p univ isOpen_univ (subset_univ _)
  obtain ⟨B,qb,lb,ab⟩ := q (H '' interior A) (H.isOpenMap _ isOpen_interior) (image_mono la)
  rw [H.image_interior] at ab
  obtain ⟨C,pc,lc,bc⟩ := p (H ⁻¹' interior B) (isOpen_interior.preimage H.continuous)
    (image_subset_iff.mp lb)
  have bc' := image_subset_iff.mpr bc
  obtain ⟨D,qd,-,cd⟩ := q (H '' interior C) (H.isOpenMap _ isOpen_interior) (image_mono lc)
  rw [H.image_interior] at cd
  have ac : C ⊆ interior A := by
    intro x hx
    have hy := ab (interior_subset (bc' (mem_image_of_mem H hx)))
    rw [← H.image_interior] at hy
    exact (H.injective.mem_set_image).mp hy
  have bd : D ⊆ interior B := fun _ hd => bc' (interior_subset (cd hd))
  obtain ⟨s,hs,ps,es⟩ := sp A pa C pc ac
  obtain ⟨t,ht,pt,et⟩ := sq B qb D qd bd
  exact ⟨s,t,hs,ht,ps,pt,interleaved_of_shells (es.map H) et ab bc' cd⟩

theorem transfer_by_bases (H : Space ≃ₜ Space) {L : Set Space}
    (src : TorusBasis L) (tgt : TorusBasis (H '' L)) : PreservesRound H :=
  (shells_of_bases H src tgt).preserves

end
end Tame.Cylinder

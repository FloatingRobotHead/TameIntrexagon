module
public import BoundaryPure
public import TriangleFaces
public import InducedFaces

/-!
# Every simplex of the boundary lies in a boundary triangle

Realize a simplex at its barycenter. Boundary purity extends that
support to a three-element support, which lies in the induced nerve.
The resulting incidence statement is independent of the numbering.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Terminal
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem boundary_cofaces (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    {k : ℕ} (pos : 0 < k) (t : Overlap (induced D.star W) k) :
    ∃ s : Overlap (induced D.star W) 3, t.val ⊆ s.val := by
  classical
  obtain ⟨x,hx⟩ := D.overlap_point (includeFace D.star W t) pos
  have inc : {i | x ∈ D.star i} ⊆ W := by
    rw [hx]
    exact (include_range D.star W _).mp (mem_range_self t)
  have mark : x ∈ H.interiorSetᶜ := by
    rw [← D.e.apply_symm_apply x,bd]
    exact fun i hi => inc ((D.in_star_iff _ i).mpr hi)
  obtain ⟨y,hy,keep,size⟩ := D.boundary_pure charts x mark
  let a := Finset.univ.filter fun i => y ∈ D.star i
  have eq : (↑a : Set D.V) = {i | y ∈ D.star i} := by ext; simp [a]
  have card : a.card = 3 := by rw [← Set.ncard_coe_finset,eq,size]
  let b : Overlap D.star 3 := ⟨a,card,y,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have part : (↑b.val : Set D.V) ⊆ W := by
    change (↑a : Set D.V) ⊆ W
    rw [eq]
    have mem := (bd (D.e.symm y)).mp (by rwa [D.e.apply_symm_apply])
    exact fun i hi => mem i ((D.in_star_iff _ i).mp hi)
  obtain ⟨s,hs⟩ := (include_range D.star W b).mpr part
  refine ⟨s,(include_subset D.star W t s).mp ?_⟩
  rw [hs]
  intro i hi
  have m : x ∈ D.star i := (Set.ext_iff.mp hx i).mpr hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,keep i m⟩

end Presentation.Rise.Triangulation

theorem Terminal.overlap_full_cover {V X : Type} (U : V → Set X) (S : Skeleton)
    (v : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (ne : ∀ i, (U i).Nonempty)
    (pure : ∀ {k : ℕ}, 0 < k → ∀ t : Overlap U k, ∃ s : Overlap U 3, t.val ⊆ s.val) :
    (∀ w, ∃ a, w = S.left a ∨ w = S.right a) ∧ (∀ a, ∃ t, a ∈ S.sidesOf t) := by
  classical
  constructor
  · intro w
    obtain ⟨x,hx⟩ := ne (v w)
    let p : Overlap U 1 := ⟨{v w},Finset.card_singleton _,x,
      fun i hi => (Finset.mem_singleton.mp hi).symm ▸ hx⟩
    obtain ⟨s,sub⟩ := pure (by decide) p
    have m : v w ∈ s.val := sub (Finset.mem_singleton_self _)
    have strict : p.val ⊂ s.val := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
      have bad := congrArg Finset.card eq
      rw [p.property.1,s.property.1] at bad
      contradiction⟩
    obtain ⟨i,hi,diff⟩ := Finset.exists_of_ssubset strict
    have d : i ≠ v w := fun h => diff (Finset.mem_singleton.mpr h)
    obtain ⟨y,hy⟩ := s.property.2
    let edge : Overlap U 2 := ⟨{i,v w},Finset.card_pair d,y,by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|q
      · exact hy _ hi
      rw [Finset.mem_singleton.mp q]
      exact hy _ m⟩
    obtain ⟨a,ha⟩ := E.surjective edge
    have here : v w ∈ (E a).val := by
      rw [ha]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨a,((ends a (v w)).mp here).imp (fun h => v.injective h) (fun h => v.injective h)⟩
  intro a
  obtain ⟨s,sub⟩ := pure (by decide) (E a)
  exact ⟨T.symm s,(sides _ _).mpr (by rwa [T.apply_symm_apply])⟩

end
end WeakSakuma
end

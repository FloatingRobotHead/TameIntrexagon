module
public import DiskEdges
public import PlanarOpen

/-!
# Interior supports extend to triangles

Choose an interior point with maximal support among the extensions
of the given support. All nearby points have exactly this support.
If it had at most two elements then a single barycentric coordinate
would embed a neighborhood in a line, violating planar openness.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function Filter DiskEdge
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (K : Tower.Complex V) (coord : StandardDisk ≃ₜ ↥K.points)

theorem disk_coface (dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3)
    (z : StandardDisk) (hz : ‖z.val‖ < 1) (supp : Finset V)
    (hs : ∀ i, i ∈ supp ↔ (coord z).val i ≠ 0) :
    ∃ S : Finset V, S.card = 3 ∧ supp ⊆ S ∧ ∃ x ∈ K.points, ∀ i ∈ S, x i ≠ 0 := by
  let active (x : ↥K.points) := Finset.univ.filter fun i => x.val i ≠ 0
  have act (x : ↥K.points) (i : V) : i ∈ active x ↔ x.val i ≠ 0 := by simp [active]
  let C := Finset.univ.powerset.filter fun S : Finset V =>
    supp ⊆ S ∧ ∃ x : ↥K.points, ‖(coord.symm x).val‖ < 1 ∧ active x = S
  have mem (x : ↥K.points) (h : ‖(coord.symm x).val‖ < 1) (sub : supp ⊆ active x) :
      active x ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),sub,x,h,rfl⟩
  have ini : active (coord z) ∈ C := mem _ (by simpa using hz)
    (fun i hi => (act _ i).mpr ((hs i).mp hi))
  obtain ⟨S,hS,maximal⟩ := C.exists_max_image Finset.card ⟨_,ini⟩
  obtain ⟨sub,x,hx,same⟩ := (Finset.mem_filter.mp hS).2
  have atx (i) : i ∈ S ↔ x.val i ≠ 0 := same ▸ act x i
  have card : S.card ≤ 3 := by
    rw [← Set.ncard_coe_finset,show (↑S : Set V) = {i | x.val i ≠ 0} from Set.ext atx]
    exact dim _ x.property
  refine ⟨S,?_,sub,x.val,x.property,fun i hi => (atx i).mp hi⟩
  by_contra small
  have near : ∀ᶠ y in 𝓝 x, S ⊆ active y := by
    change ∀ᶠ y in 𝓝 x, ∀ ⦃i⦄, i ∈ S → i ∈ active y
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ S
    · exact (coord_nhds x i ((atx i).mp hi)).mono fun y hy _ => (act y i).mpr hy
    exact Eventually.of_forall (fun _ a => (hi a).elim)
  have inside : ∀ᶠ y in 𝓝 x, ‖(coord.symm y).val‖ < 1 :=
    coord.symm.continuous.subtype_val.norm.continuousAt (gt_mem_nhds hx)
  have nh : {y | active y = S} ∈ 𝓝 x := by
    exact (near.and inside).mono fun y hy =>
      (Finset.eq_of_subset_of_card_le hy.1 (maximal _ (mem _ hy.2 (sub.trans hy.1)))).symm
  have nonempty : S.Nonempty := by
    by_contra no
    have zero (i : V) : x.val i = 0 := by_contra fun ne => no ⟨i,(atx i).mpr ne⟩
    have h := K.total _ x.property
    simp [zero] at h
  obtain ⟨i,hi⟩ := nonempty
  have rem : (S.erase i).card ≤ 1 := by rw [Finset.card_erase_of_mem hi]; omega
  have other : ∃ j, ∀ k ∈ S, k ≠ i → k = j := by
    by_cases ne : (S.erase i).Nonempty
    · obtain ⟨j,hj⟩ := ne
      exact ⟨j,fun k hk ki => Finset.card_le_one.mp rem k (Finset.mem_erase.mpr ⟨ki,hk⟩) j hj⟩
    exact ⟨i,fun k hk ki => False.elim (ne ⟨k,Finset.mem_erase.mpr ⟨ki,hk⟩⟩)⟩
  obtain ⟨j,hj⟩ := other
  let f (y : ↥K.points) : P := (y.val i,0)
  have cf : Continuous f := ((continuous_apply i).comp continuous_subtype_val).prodMk continuous_const
  have op : PlaneRule := fun h c inj => plane_interior h c inj
  apply no_half coord op hx nh cf _ rfl (fun _ _ => le_rfl)
  intro y hy t ht e
  apply from_all_but_one y t j
  intro k kj
  by_cases ki : k = i
  · subst k
    exact congrArg Prod.fst e
  have off (u : ↥K.points) (hu : active u = S) : u.val k = 0 :=
    by_contra fun ne => kj (hj k (hu ▸ (act u k).mpr ne) ki)
  exact (off y hy).trans (off t ht).symm

end
end WeakSakuma.Tower.Complex
end

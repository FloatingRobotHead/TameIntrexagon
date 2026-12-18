module
public import TerminalEuler
public import FlatLoop
public import DiskOrientation
public import SideCount
public import Piece
public import JoinedSkeleton

/-!
# The nerve of a marked disk

Contractibility rules out connected double covers. For an edge, the third
vertices of its incident triangles are distinguished by the two signs of
the coherent orientation on the triangulated disk.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Tower Terminal Position
open scoped Classical
noncomputable section

variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem star_exact : CoversExact D.star := by
  letI := disk_contractible
  apply D.K.star_cover D.e
  intro p _
  let A : Stage StandardDisk := ⟨StandardDisk,id,continuous_id⟩
  obtain ⟨g,cg,lift⟩ := lift_disk A p
  exact p.multi (injective_of_section p.cov cg lift)

theorem star_thin (S : Skeleton) (E : Fin S.e ≃ Overlap D.star 2)
    (T' : Fin S.f ≃ Overlap D.star 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T' t).val) :
    S.thin Finset.univ := by
  obtain ⟨u,inj⟩ := disk_orientation D.e.symm
  intro a
  obtain ⟨i,j,ij,edge⟩ := Finset.card_eq_two.mp (E a).property.1
  let W := {k : D.V | i ≠ k ∧ j ≠ k ∧ present D.K {i,j,k}}
  let sign (k : D.V) := u.mag i j k
  have nz (k) (hk : k ∈ W) : sign k ≠ 0 := inj.ne ij hk.1 hk.2.1 hk.2.2
  have mono (k) (hk : k ∈ W) (l) (hl : l ∈ W) (pos : 0 < sign k * sign l) : k = l := by
    by_contra kl
    exact pos.not_ge (inj.adj ij hk.1 hk.2.1 hl.1 hl.2.1 kl hk.2.2 hl.2.2).le
  have bound := (side_count W sign nz mono).1
  let C := Finset.univ.filter fun t => a ∈ S.sidesOf t
  have extra (t : Fin S.f) : ∃ k : D.V, t ∈ C → k ∈ W ∧ (T' t).val = {i,j,k} := by
    by_cases ht : t ∈ C
    · have sub := (sides a t).mp (Finset.mem_filter.mp ht).2
      have proper : (E a).val ⊂ (T' t).val := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
        intro eq
        have h := congrArg Finset.card eq
        rw [(E a).property.1,(T' t).property.1] at h
        contradiction
      obtain ⟨k,mem,off⟩ := Finset.exists_of_ssubset proper
      have out : k ≠ i ∧ k ≠ j := by simpa [edge] using off
      have eq : (T' t).val = {i,j,k} := by
        have next : insert k (E a).val = (T' t).val :=
          Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨mem,sub⟩)
            (by rw [Finset.card_insert_of_notMem off,(E a).property.1,(T' t).property.1])
        rw [← next,edge]
        ext x
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
      obtain ⟨z,hz⟩ := (T' t).property.2
      rw [eq] at hz
      exact ⟨k,fun _ => ⟨⟨out.1.symm,out.2.symm,_,(D.e.symm z).property,
        fun l hl => (D.in_star_iff z l).mp (hz l hl)⟩,eq⟩⟩
    exact ⟨i,fun h => (ht h).elim⟩
  choose v hv using extra
  change C.card ≤ 2
  rw [← Set.ncard_coe_finset]
  refine le_trans (Set.ncard_le_ncard_of_injOn v (fun t ht => (hv t ht).1) ?_) bound
  intro t ht r hr eq
  apply T'.injective
  apply Subtype.ext
  rw [(hv t ht).2,(hv r hr).2,eq]

theorem thin (N : Numbered D.star) : N.sk.thin Finset.univ :=
  D.star_thin N.sk N.E N.T N.sides

theorem exactness (N : Numbered D.star) : N.sk.AllExact :=
  N.nerve.exact_of_equiv N.v D.star_exact

end
end WeakSakuma.FlatLoop
end

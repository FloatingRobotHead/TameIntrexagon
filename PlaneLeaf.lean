module

public import PlaneBridge

@[expose] public section

/-!
# A leaf in every nonempty subfamily

Among subsets with at most one outgoing edge, take one of least positive
cardinality. Its distinguished vertex has no other internal neighbor,
since cutting such an edge would give a smaller subset of the same kind.
-/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)
variable {ι : Type*} {s : Finset ι}

private def outgoing (A : ι → Set P) (t u : Finset ι) :=
  ∃ i ∈ u, ∃ b : ι, ∀ k ∈ u, ∀ l ∈ t, l ∉ u → (A k ∩ A l).Nonempty → k = i ∧ l = b

private theorem leaf_within (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {t : Finset ι} (sub : t ⊆ s) {z : Finset ι} (zt : z ⊆ t) (all : outgoing A t z) :
    ∃ i ∈ z, ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k →
      (A i ∩ A j).Nonempty → (A i ∩ A k).Nonempty → j = k := by
  classical
  obtain ⟨u,hu,minimal⟩ := (z.powerset.filter (outgoing A t)).exists_min_image Finset.card
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),all⟩⟩
  obtain ⟨ut,i,hi,b,edge⟩ := Finset.mem_filter.mp hu
  have uz := Finset.mem_powerset.mp ut
  have inside := uz.trans zt
  have hit := inside hi
  have only (j) (hj : j ∈ t) (ij : i ≠ j) (touch : (A i ∩ A j).Nonempty) :
      j = b := by
    by_cases ju : j ∈ u
    · obtain ⟨D,dj,di,cut⟩ := plane_bridge A cp conn no3 exterior
        (sub hj) (sub hit) ij.symm (by rwa [inter_comm])
      let v := u.filter (· ∈ D)
      have vu : v ⊆ u := Finset.filter_subset _ _
      have lt : v ⊂ u := Finset.ssubset_def.mpr
        ⟨vu,fun h => di (Finset.mem_filter.mp (h hi)).2⟩
      have ok : outgoing A t v := by
        refine ⟨j,Finset.mem_filter.mpr ⟨ju,dj⟩,i,?_⟩
        intro k hk l hl out adj
        obtain ⟨ku,kd⟩ := Finset.mem_filter.mp hk
        have lu : l ∈ u := by
          by_contra n
          exact di ((edge k ku l hl n adj).1 ▸ kd)
        exact cut k (sub (inside ku)) l (sub hl) kd
          (fun ld => out (Finset.mem_filter.mpr ⟨lu,ld⟩)) adj
      exact ((Finset.card_lt_card lt).not_ge (minimal v (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (vu.trans uz),ok⟩))).elim
    exact (edge i hi j hj ju touch).2
  exact ⟨i,uz hi,fun j hj k hk ij ik a c => (only j hj ij a).trans (only k hk ik c).symm⟩

theorem plane_leaf (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {t : Finset ι} (sub : t ⊆ s) (ne : t.Nonempty) :
    ∃ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k →
      (A i ∩ A j).Nonempty → (A i ∩ A k).Nonempty → j = k := by
  obtain ⟨i,hi⟩ := ne
  exact leaf_within A cp conn no3 exterior sub (Finset.Subset.refl _)
    ⟨i,hi,i,fun _ _ _ hl n _ => (n hl).elim⟩

theorem plane_other_leaf (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {t : Finset ι} (sub : t ⊆ s) {r j : ι} (hr : r ∈ t) (hj : j ∈ t)
    (jr : j ≠ r) (adj : (A j ∩ A r).Nonempty) :
    ∃ i ∈ t, i ≠ r ∧ ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k →
      (A i ∩ A j).Nonempty → (A i ∩ A k).Nonempty → j = k := by
  classical
  obtain ⟨D,dj,dr,cut⟩ := plane_bridge A cp conn no3 exterior (sub hj) (sub hr) jr adj
  let z := t.filter (· ∈ D)
  have zt : z ⊆ t := Finset.filter_subset _ _
  have ok : outgoing A t z := by
    refine ⟨j,Finset.mem_filter.mpr ⟨hj,dj⟩,r,?_⟩
    intro k hk l hl nz h
    exact cut k (sub (zt hk)) l (sub hl) (Finset.mem_filter.mp hk).2
      (fun e => nz (Finset.mem_filter.mpr ⟨hl,e⟩)) h
  obtain ⟨i,hi,leaf⟩ := leaf_within A cp conn no3 exterior sub zt ok
  exact ⟨i,zt hi,fun e => dr (e ▸ (Finset.mem_filter.mp hi).2),leaf⟩

end Tame

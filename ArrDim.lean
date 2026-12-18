module
public import Arrangement

/-!
# Dimension of the order complex of an affine arrangement

The planes containing a face determine its translation space. Passing to
a proper subface adds a plane that cuts this space strictly. Thus the
dimension takes distinct values in {0,1,2,3} along every chain of faces.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Function
noncomputable section

variable {J : Type} [Fintype J] (A : Arrangement J)

/-- Directions parallel to all the planes containing the face. -/
def tangent (i : A.V) : Submodule ℝ R3 :=
  ⨅ k : {k : J // (A.test k).eval (A.center i) = 0}, (A.test k.val).L.ker

theorem mem_tangent {i : A.V} {x : R3} :
    x ∈ A.tangent i ↔ ∀ k, (A.test k).eval (A.center i) = 0 → (A.test k).L x = 0 := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

theorem active_mono {i j : A.V} (h : i.val ⊆ j.val) (k : J)
    (e : (A.test k).eval (A.center i) = 0) : (A.test k).eval (A.center j) = 0 := by
  rw [← A.center_label i,← A.center_label j] at h
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  exact (neg k e.le).antisymm (pos k e.ge)

theorem tangent_le {i j : A.V} (h : i.val ⊆ j.val) : A.tangent j ≤ A.tangent i := by
  intro v hv
  exact A.mem_tangent.mpr fun k e => A.mem_tangent.mp hv k (A.active_mono h k e)

theorem center_sub_mem {i j : A.V} (h : i.val ⊆ j.val) :
    A.center i - A.center j ∈ A.tangent i := by
  apply A.mem_tangent.mpr
  intro k e
  rw [map_sub,sub_eq_zero]
  exact (sub_eq_zero.mp e).trans (sub_eq_zero.mp (A.active_mono h k e)).symm

/-- A strict inclusion of sign labels gains an active plane. -/
theorem new_active {i j : A.V} (h : i.val ⊂ j.val) :
    ∃ k, (A.test k).eval (A.center j) = 0 ∧ (A.test k).eval (A.center i) ≠ 0 := by
  have sub := h.1
  rw [← A.center_label i,← A.center_label j] at sub
  obtain ⟨pos,neg⟩ := A.sub_iff.mp sub
  by_contra! no
  apply h.2
  rw [← A.center_label i,← A.center_label j]
  apply A.sub_iff.mpr
  constructor
  · intro k hk
    by_contra! lt
    exact lt.ne (no k ((neg k lt.le).antisymm hk))
  intro k hk
  by_contra! lt
  exact lt.ne' (no k (hk.antisymm (pos k lt.le)))

theorem tangent_lt {i j : A.V} (h : i.val ⊂ j.val) : A.tangent j < A.tangent i := by
  refine lt_of_le_not_ge (A.tangent_le h.1) fun bad => ?_
  obtain ⟨k,ej,ei⟩ := A.new_active h
  have e := A.mem_tangent.mp (bad (A.center_sub_mem h.1)) k ej
  rw [map_sub,sub_eq_zero] at e
  exact ei (sub_eq_zero.mpr (e.trans (sub_eq_zero.mp ej)))

def rank (i : A.V) := Module.finrank ℝ (A.tangent i)

theorem rank_drop {i j : A.V} (h : i.val ⊂ j.val) : A.rank j < A.rank i :=
  Submodule.finrank_lt_finrank_of_lt (A.tangent_lt h)

theorem rank_le (i : A.V) : A.rank i ≤ 3 := by
  have n : Module.finrank ℝ R3 = 3 := by norm_num [R3]
  exact (A.tangent i).finrank_le.trans_eq n

theorem rank_inj {i j : A.V} (h : i.val ⊆ j.val ∨ j.val ⊆ i.val)
    (e : A.rank i = A.rank j) : i = j := by
  by_contra ne
  have nv : i.val ≠ j.val := fun v => ne (Subtype.ext v)
  rcases h with l|r
  · exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨l,nv⟩)).ne e.symm
  exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨r,nv.symm⟩)).ne e

theorem dim (u : A.V → ℝ) (hu : u ∈ A.K.points) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 4 := by
  let r : A.V → Fin 4 := fun i => ⟨A.rank i,Nat.lt_succ_of_le (A.rank_le i)⟩
  have inj : InjOn r {i | u i ≠ 0} := fun i hi j hj e =>
    A.rank_inj (hu.2.2 i j hi hj) (congrArg Fin.val e)
  have bound := Set.ncard_le_ncard_of_injOn r (fun i _ => mem_univ (r i)) inj
  simpa only [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] using bound

end
end WeakSakuma.Arrangement
end

module
public import TerminalCells

/-!
# The convex hulls of a finite barycentric complex

Each realized support contributes a single convex hull of coordinate
vertices. Face closure recovers every point in the hull, including the
ones where a barycentric coordinate is zero.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set
noncomputable section

theorem hulls {V : Type} [Fintype V] (K : Tower.Complex V) {k : ℕ}
    (dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ k) :
    FiniteHulls K.points k := by
  classical
  let v (i j : V) : ℝ := if j = i then 1 else 0
  let supports := (fun x : V → ℝ => {i | x i ≠ 0}) '' K.points
  refine finite_hulls (C := supports) (s := fun s => v '' s) (toFinite _) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(toFinite _).image v,(ncard_image_le (toFinite _)).trans (dim x hx)⟩
  refine Subset.antisymm ?_ ?_
  · intro x hx
    let s := {i | x i ≠ 0}
    refine mem_iUnion₂.mpr ⟨s,⟨x,hx,rfl⟩,?_⟩
    have tot : ∑ i ∈ s.toFinset, x i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        simpa [s] using hi)).trans (K.total x hx)
    have sum : ∑ i ∈ s.toFinset, x i • v i = x := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq]
      by_cases h : x j = 0 <;> simp [s,h]
    rw [← sum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => K.nonneg _ hx i) tot
      (fun i hi => subset_convexHull ℝ _ ⟨i,mem_toFinset.mp hi,rfl⟩)
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := mem_iUnion₂.mp hy
  let face := {z : V → ℝ | (∀ j, 0 ≤ z j) ∧ (∑ j, z j) = 1 ∧ ∀ j, x j = 0 → z j = 0}
  have sub : v '' {i | x i ≠ 0} ⊆ face := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨fun j => ?_,by simp [v],fun j hj => if_neg ?_⟩
    · unfold v
      split <;> norm_num
    exact fun h : j = i => hi (h ▸ hj)
  have cv : Convex ℝ face := by
    rintro a ⟨an,at',az⟩ b ⟨bn,bt,bz⟩ r t hr ht h
    refine ⟨fun j => add_nonneg (mul_nonneg hr (an j)) (mul_nonneg ht (bn j)),?_,?_⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,at',bt,mul_one,h]
    intro j hj
    simp [az j hj,bz j hj]
  obtain ⟨nonneg,total,zero⟩ := convexHull_min sub cv mem
  exact K.face x hx y nonneg total zero

end
end WeakSakuma.Tower.Complex
end

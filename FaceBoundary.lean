module
public import EdgeCycle

/-!
# Face boundaries have even degree

The boundary of a selection of triangles consists of exactly the edges
incident to an odd number of selected triangles. Its degree at a vertex
is even because the composite coboundary vanishes on the vertex atom.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton)

/-- Select the boundary edges by counting the incident faces modulo two. -/
def faceBoundary (B : Finset (Fin S.f)) : Finset (Fin S.e) :=
  Finset.univ.filter fun i => Odd (B.filter fun t => i ∈ S.sidesOf t).card

theorem boundary_sum (distinct : S.Distinct) (B : Finset (Fin S.f)) (x : Vec S.e) :
    (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ S.faceBoundary B, x i := by
  obtain ⟨A,eq⟩ := dual_support (S.d₁.dualMap (∑ t ∈ B, readBit t))
  have fill (y : Vec S.e) : (∑ t ∈ B, S.d₁ y t) = ∑ i ∈ A, y i := by
    have h := DFunLike.congr_fun eq y
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at h
    exact h
  have edges : S.faceBoundary B = A := by
    ext i
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.fill_parity distinct fill i
  rw [edges,fill]

/-- The boundary edges have even degree at every vertex. -/
theorem boundary_even (tri : S.Triangles) (distinct : S.Distinct)
    (dis : ∀ i, S.left i ≠ S.right i) (B : Finset (Fin S.f)) :
    ∃ A : Finset (Fin S.e), (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card := by
  refine ⟨S.faceBoundary B,S.boundary_sum distinct B,fun v => ?_⟩
  have zero : S.d₁ (S.d₀ (atom v)) = 0 :=
    LinearMap.mem_ker.mp (S.complex tri ⟨_,rfl⟩)
  have inc (i : Fin S.e) : S.d₀ (atom v) i =
      if S.left i = v ∨ S.right i = v then 1 else 0 := by
    change atom v (S.left i) + atom v (S.right i) = _
    by_cases h : S.left i = v
    · have ne : S.right i ≠ v := fun e => dis i (h.trans e.symm)
      simp [atom,Pi.basisFun_apply,h,ne]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
  have h := S.boundary_sum distinct B (S.d₀ (atom v))
  simp only [zero,Pi.zero_apply,Finset.sum_const_zero,inc,Finset.sum_boole] at h
  rw [Nat.even_iff,← ZMod.val_natCast,← h,ZMod.val_zero]

end
end WeakSakuma.Terminal.Skeleton
end

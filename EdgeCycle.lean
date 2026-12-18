module
public import StarSkeleton

/-!
# Explicit mod-two fillings of edge cycles

Test the boundary at each vertex. Exactness provides a dual functional
on triangles, and its nonzero coordinates select a finite filling.
Testing on a single edge recovers the parity of the incidence count.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section

/-- Over the two-element field a chain is the sum of the coordinate
functionals on its support. -/
theorem dual_support {n : ℕ} (φ : Dual Bit (Vec n)) :
    ∃ B : Finset (Fin n), φ = ∑ t ∈ B, readBit t := by
  let B := Finset.univ.filter (fun t => φ (atom t) ≠ 0)
  refine ⟨B,?_⟩
  apply (Pi.basisFun Bit (Fin n)).ext
  intro t
  rw [LinearMap.sum_apply]
  change φ (atom t) = ∑ j ∈ B, atom t j
  have ev : (∑ j ∈ B, atom t j) = if t ∈ B then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  rw [ev]
  have one : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
  by_cases h : φ (atom t) = 0
  · simp [B,h]
  simp [B,one _ h]

variable (S : Skeleton)

/-- The edge sum of a union of cycles bounds a set of triangles. -/
theorem fill_cycle (tri : S.Triangles) (ex : S.AllExact) (A : Finset (Fin S.e))
    (degree : ∀ v, (A.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (A.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2)
    (dis : ∀ i, S.left i ≠ S.right i) :
    ∃ B : Finset (Fin S.f), ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i := by
  have bound : (∑ i ∈ A, readBit i) ∈ LinearMap.range S.d₁.dualMap := by
    rw [← S.edge_cycles tri ex]
    apply LinearMap.mem_ker.mpr
    apply (Pi.basisFun Bit (Fin S.v)).ext
    intro v
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply]
    change (∑ i ∈ A, S.d₀ (atom v) i) = 0
    have inc (i : Fin S.e) : S.d₀ (atom v) i =
        if S.left i = v ∨ S.right i = v then 1 else 0 := by
      change atom v (S.left i) + atom v (S.right i) = _
      by_cases h : S.left i = v
      · have ne : S.right i ≠ v := fun e => dis i (h.trans e.symm)
        simp [atom,Pi.basisFun_apply,h,ne]
      simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
    simp only [inc,Finset.sum_boole]
    rcases degree v with h|h <;> rw [h] <;> decide
  obtain ⟨φ,hφ⟩ := bound
  obtain ⟨B,rfl⟩ := dual_support φ
  refine ⟨B,fun x => ?_⟩
  have eq := DFunLike.congr_fun hφ x
  rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at eq
  exact eq

/-- The edge lies on the boundary precisely when it occurs in an odd
number of the chosen triangles. -/
theorem fill_parity (distinct : S.Distinct) {A : Finset (Fin S.e)} {B : Finset (Fin S.f)}
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) (i : Fin S.e) :
    Odd (B.filter (fun t => i ∈ S.sidesOf t)).card ↔ i ∈ A := by
  have h := fill (atom i)
  have eval : (∑ j ∈ A, atom i j) = if i ∈ A then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  simp only [eval,side_bit distinct,Finset.sum_boole] at h
  rw [Nat.odd_iff,← ZMod.val_natCast,h]
  split <;> simp_all only [ZMod.val_one,ZMod.val_zero,zero_ne_one]

end
end WeakSakuma.Terminal.Skeleton
end

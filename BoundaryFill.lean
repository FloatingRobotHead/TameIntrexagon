module
public import SakumaIII

/-!
# Filling a cycle within the boundary subcomplex

Pull the edge set back to the boundary. Every vertex cochain there
extends to the whole complex, so the pulled-back cycle vanishes on all
boundary coboundaries. Exactness then gives a filling by boundary
triangles, whose inclusion preserves the incidence equation.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

theorem boundary_fill (S B : Skeleton) (e : Fin B.e ↪ Fin S.e) (b : Fin B.f ↪ Fin S.f)
    (ex : B.AllExact) (verts : ∀ y : Vec B.v, ∃ z : Vec S.v, S.d₀ z ∘ e = B.d₀ y)
    (chain : ∀ x, S.d₁ x ∘ b = B.d₁ (x ∘ e)) (A : Finset (Fin S.e))
    (inc : ∀ a ∈ A, a ∈ Set.range e) (cycle : ∀ z : Vec S.v, ∑ a ∈ A, S.d₀ z a = 0) :
    ∃ C : Finset (Fin S.f), (∀ t ∈ C, t ∈ Set.range b) ∧
      ∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = ∑ i ∈ A, x i := by
  let D := Finset.univ.filter fun i => e i ∈ A
  have eq : D.map e = A := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hi).2
    intro h
    obtain ⟨i,rfl⟩ := inc a h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have sum (x : Vec S.e) : (∑ i ∈ D, (x ∘ e) i) = ∑ i ∈ A, x i := by
    rw [← eq,Finset.sum_map]
    rfl
  have bound : (∑ i ∈ D, readBit i) ∈ LinearMap.range B.d₁.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨y,rfl⟩ := B.allExact_iff.mp ex hx
    obtain ⟨z,hz⟩ := verts y
    rw [LinearMap.sum_apply,← hz]
    exact (sum (S.d₀ z)).trans (cycle z)
  obtain ⟨φ,hφ⟩ := bound
  obtain ⟨C,rfl⟩ := Skeleton.dual_support φ
  refine ⟨C.map b,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact mem_range_self _
  intro x
  have eval := DFunLike.congr_fun hφ (x ∘ e)
  rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply,← chain x] at eval
  rw [Finset.sum_map]
  exact eval.trans (sum x)

end
end WeakSakuma.Terminal
end

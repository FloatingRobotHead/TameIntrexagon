module
public import InducedChain

/-!
# Extending vertex cochains from an induced nerve

The edge coboundary is a sum over the two endpoint labels. Extending
a vertex assignment by zero on the omitted labels therefore recovers
its coboundary on every included edge, with no ordering requirement.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X)

theorem sum_endpoints (S : Skeleton) (v : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (f : V → Bit) (a : Fin S.e) :
    S.d₀ (f ∘ v) a = ∑ i ∈ (E a).val, f i := by
  classical
  have eq : (E a).val = {v (S.left a),v (S.right a)} := by
    ext i
    simp [ends]
  have ne : v (S.left a) ≠ v (S.right a) := by
    intro h
    have count := (E a).property.1
    simp [eq,h] at count
  change f (v (S.left a)) + f (v (S.right a)) = _
  simp [eq,ne]

theorem induced_vertex (W : Set V) (S B : Skeleton) (v : Fin S.v ≃ V) (v' : Fin B.v ≃ ↥W)
    (E : Fin S.e ≃ Overlap U 2) (E' : Fin B.e ≃ Overlap (induced U W) 2)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (ends' : ∀ a i, i ∈ (E' a).val ↔ i = v' (B.left a) ∨ i = v' (B.right a))
    (y : Vec B.v) : ∃ z : Vec S.v, S.d₀ z ∘ indexMap U W E E' = B.d₀ y := by
  classical
  let f (i : V) : Bit := if h : i ∈ W then y (v'.symm ⟨i,h⟩) else 0
  let g (i : ↥W) : Bit := f i.val
  have eq : g ∘ v' = y := by
    funext a
    simp [g,f]
  refine ⟨f ∘ v,?_⟩
  funext a
  rw [Function.comp_apply,sum_endpoints U S v E ends,index_apply]
  change (∑ i ∈ (E' a).val.map (Embedding.subtype (· ∈ W)), f i) = _
  rw [Finset.sum_map]
  exact (sum_endpoints (induced U W) B v' E' ends' g a).symm.trans (by rw [eq])

end
end WeakSakuma.Terminal
end

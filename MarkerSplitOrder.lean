module

public import MarkerContact
public import MarkerNeighborhood

@[expose] public section

/-!
# Splitting the second of five times

The replacement pair can lie anywhere in the open gap between the
first and third times, provided it has the prescribed relative order.
-/
namespace Tame.Triangle
open Set

variable {p : Fin 5 → ℝ}

theorem FiveOrder.gap (ord : FiveOrder p) : p 1 ∈ uIoo (p 0) (p 2) := by
  rcases ord with ⟨inc,_⟩ | ⟨dec,_⟩
  · exact mem_uIoo_of_lt (inc (by decide)) (inc (by decide))
  · exact mem_uIoo_of_gt (dec (by decide)) (dec (by decide))

theorem FiveOrder.split (ord : FiveOrder p) (b : Bool) (m z : ℝ)
    (mid : if b then (p 0 < m ∧ m < z ∧ z < p 2) ∨ (p 2 < z ∧ z < m ∧ m < p 0)
      else (p 0 < z ∧ z < m ∧ m < p 2) ∨ (p 2 < m ∧ m < z ∧ z < p 0)) :
    MarkedOrder b (p 0) m z (p 2) (p 3) (p 4) := by
  have insert (x y : ℝ)
      (h : (p 0 < x ∧ x < y ∧ y < p 2) ∨ (p 2 < y ∧ y < x ∧ x < p 0)) :
      MarkerOrder (p 0) x y (p 2) (p 3) (p 4) := by
    rcases ord with ⟨inc,span⟩ | ⟨dec,span⟩ <;> rcases h with ⟨a,c,d⟩ | ⟨a,c,d⟩
    · exact Or.inl ⟨a,c,d,inc (by decide),inc (by decide),span⟩
    · exact ((inc (by decide : (0 : Fin 5) < 2)).asymm (a.trans (c.trans d))).elim
    · exact ((dec (by decide : (0 : Fin 5) < 2)).asymm (a.trans (c.trans d))).elim
    · exact Or.inr ⟨dec (by decide),dec (by decide),a,c,d,span⟩
  cases b
  · exact insert z m mid
  · exact insert m z mid

end Tame.Triangle

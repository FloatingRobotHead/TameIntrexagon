module
public import LinkCount
public import LinkLower

/-!
# Euler lower bound summed over the vertex links

The contribution of an interior vertex is at least two and that of a
boundary vertex is at least one. Counting flags converts the resulting
sum to a bound on the numbers of edges, triangles and tetrahedra.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

theorem link_euler {V X : Type} [Fintype V] (U : V → Set X) (W : Set V)
    (ex : ∀ v, CoversExact (linkFamily U v))
    (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val)
    (pair : ∀ v : V, v ∉ W → ∀ t : Overlap U 3, v ∈ t.val →
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = 2) :
    2 * (Nat.card V : ℤ) - W.ncard ≤ 2 * Nat.card (Overlap U 2) -
      3 * Nat.card (Overlap U 3) + 4 * Nat.card (Overlap U 4) := by
  classical
  have each (v : V) : 2 - (if v ∈ W then (1:ℤ) else 0) ≤
      Nat.card (Overlap (linkFamily U v) 1) - Nat.card (Overlap (linkFamily U v) 2) +
      Nat.card (Overlap (linkFamily U v) 3) := by
    obtain ⟨s,hs⟩ := tet v
    let t := Overlap.dropVertex U v (k := 3) ⟨s,hs⟩
    have ne : ∃ i, (linkFamily U v i).Nonempty := by
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < t.val.card by rw [t.property.1]; decide)
      obtain ⟨x,h⟩ := t.property.2
      exact ⟨i,x,h i hi⟩
    by_cases m : v ∈ W
    · rw [if_pos m,show (2:ℤ) - 1 = 1 by decide]
      exact link_lower _ (ex v) ne
    rw [if_neg m,sub_zero]
    apply link_lower_closed _ (ex v) ne ⟨t⟩
    intro e
    obtain ⟨a,h,eq⟩ := link_cofaces U v e
    exact eq.trans (pair v m a h)
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have w : (Finset.univ.filter (fun i => i ∈ W)).card = W.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_boole,w,Finset.sum_add_distrib,Finset.sum_sub_distrib] at all
  have one := sum_links U 1 (by decide)
  have two := sum_links U 2 (by decide)
  have three := sum_links U 3 (by decide)
  rw [one,two,three] at all
  rw [Nat.card_eq_fintype_card]
  norm_num at all ⊢
  simpa only [mul_comm (Fintype.card V : ℤ)] using all

end
end WeakSakuma.Terminal
end

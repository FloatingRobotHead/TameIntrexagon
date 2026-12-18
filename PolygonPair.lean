module

public import PolygonLabels
public import PolygonParts

@[expose] public section

/-!
# Two consecutive edges cover the nontrivial components in one plane

For a triangle, a point outside the plane rules out the edge carrying
that point. For larger polygons use general position. The pair is
chosen once for the whole plane, before choosing any component.
-/
namespace Tame.Ray.Box
open Set

theorem polygon_pair {K : Knot} {n : ℕ} (v : Fin (n+3) → Space)
    (gp : VertexGeneralPosition v) (trace : range K.curve = range (polygonMap v))
    {P : Set Space} (hp : IsPlane P) (off : ∃ x, K.curve x ∉ P) :
    ∃ j : Fin (n+3), ∀ I : Set Space, SectionInterval K P I →
      v (j+1) ∈ P ∧ I ⊆ segment ℝ (v j) (v (j+1)) ∪ segment ℝ (v (j+1)) (v (j+1+1)) := by
  have labels : ∃ j : Fin (n+3), ∀ i, v i ∈ P → v (i+1) ∈ P → i = j ∨ i = j+1 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · obtain ⟨x,hx⟩ := off
      have mem : K.curve x ∈ range (polygonMap v) := trace ▸ mem_range_self _
      rw [polygon_trace] at mem
      obtain ⟨k,t,_,eq⟩ := mem_iUnion.mp mem
      have miss : ¬ (v k ∈ P ∧ v (k+1) ∈ P) := by
        obtain ⟨H,d,_,rfl⟩ := hp
        rintro ⟨a,b⟩
        apply hx
        rw [← eq]
        simp only [mem_setOf_eq,Tame.edge,map_add,map_smul,smul_eq_mul] at a b ⊢
        rw [a,b]
        ring
      refine ⟨k+1,fun i hi hi' => ?_⟩
      apply (by decide : ∀ k i : Fin 3, i ≠ k → i = k+1 ∨ i = k+1+1) k i
      rintro rfl
      exact miss ⟨hi,hi'⟩
    exact gp.two_edges hn hp
  obtain ⟨j,hj⟩ := labels
  refine ⟨j,fun I hI => ?_⟩
  have each (x) (hx : x ∈ I) : v (j+1) ∈ P ∧
      x ∈ segment ℝ (v j) (v (j+1)) ∪ segment ℝ (v (j+1)) (v (j+1+1)) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (section_on_edges v trace hp hI hx)
    obtain ⟨⟨a,b⟩,edge⟩ := mem_iUnion.mp hi
    rcases hj i a b with rfl|rfl
    · exact ⟨b,Or.inl edge⟩
    exact ⟨a,Or.inr edge⟩
  obtain ⟨t,ht,_,eq,_⟩ := hI
  have h : K.curve t ∈ I := by
    rw [eq]
    exact mem_connectedComponentIn ⟨mem_range_self _,ht⟩
  exact ⟨(each _ h).1,fun x hx => (each x hx).2⟩

end Tame.Ray.Box

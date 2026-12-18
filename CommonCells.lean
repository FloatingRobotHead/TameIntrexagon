module
public import HullTests

/-!
# Common sign cells for two finite unions of convex hulls

Concatenate the halfspace descriptions of all pieces. Keeping the weak
signs of a point then keeps every piece containing it. The same holds
after appending an arbitrary finite list of further affine tests.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One family of tests suffices for an entire finite union. -/
theorem union_tests {M : Set E}
    (m : ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite) ∧
      M = ⋃ s ∈ S, convexHull ℝ s) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x ∈ M, ∀ y : E, (∀ i, 0 ≤ (p i).eval x → 0 ≤ (p i).eval y) → y ∈ M := by
  classical
  obtain ⟨S,fin,small,rfl⟩ := m
  letI : Fintype S := fin.fintype
  choose J inst p hp using fun s : S => hull_halfspaces s.val (small _ s.property)
  letI : ∀ s, Fintype (J s) := inst
  refine ⟨Σ s, J s,inferInstance,fun z => p z.1 z.2,?_⟩
  intro x hx y pos
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hx
  let a : S := ⟨s,hs⟩
  exact mem_iUnion₂.mpr ⟨s,hs,(hp a y).mpr (fun j => pos ⟨a,j⟩ ((hp a x).mp h j))⟩

/-- Simultaneously realize M as the region and make N stable under
passing to closed faces. The extra tests occur literally among the tests. -/
theorem common_cells {M N : Set E} (cm : IsCompact M)
    (m : ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite) ∧
      M = ⋃ s ∈ S, convexHull ℝ s)
    (n : ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite) ∧
      N = ⋃ s ∈ S, convexHull ℝ s)
    {K : Type} [Fintype K] (extra : K → AffineTest E) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells E J), A.region = M ∧
      (∀ x ∈ N, ∀ y, A.label x ⊆ A.label y → y ∈ N) ∧ ∀ k, extra k ∈ range A.test := by
  obtain ⟨I,_,p,hp⟩ := union_tests m
  obtain ⟨L,_,q,hq⟩ := union_tests n
  let A : FiniteCells E (I ⊕ L ⊕ K) :=
    { test := Sum.elim p (Sum.elim q extra)
      region := M
      compact := cm
      saturated := fun x hx y pos _ => hp x hx y (fun i => pos (.inl i)) }
  refine ⟨_,inferInstance,A,rfl,?_,fun k => ⟨.inr (.inr k),rfl⟩⟩
  intro x hx y h
  exact hq x hx y (fun i => (A.sub_iff.mp h).1 (.inr (.inl i)))

end
end WeakSakuma
end

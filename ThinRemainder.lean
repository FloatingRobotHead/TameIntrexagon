module

public import Tame.Continuation
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

namespace Tame.Continuation

open Set

/-- A nondegenerate continuum lies in one member of a countable family of
closed pieces if they are disjoint on the continuum and the closed remainder
is covered by countably many compact totally disconnected sets. -/
theorem one_closed_piece {X ι : Type*} [TopologicalSpace X] [T2Space X] [Countable ι]
    {C : Set X} (hc : IsCompact C) (conn : IsConnected C) (ne : ¬ C.Subsingleton)
    (P : ι → Set X) (closed : ∀ i, IsClosed (P i))
    (unique : ∀ x ∈ C, ∀ i j, x ∈ P i → x ∈ P j → i = j)
    (bad : IsClosed (C \ ⋃ i, P i)) (D : Set (Set X)) (count : D.Countable)
    (small : ∀ A ∈ D, IsCompact A ∧ IsTotallyDisconnected A)
    (cover : C \ ⋃ i, P i ⊆ ⋃₀ D) : ∃ i, C ⊆ P i := by
  classical
  letI : Countable D := count.to_subtype
  -- At least one point lies outside the remainder.
  have ex : ∃ x ∈ C, x ∈ ⋃ i, P i := by
    by_contra h
    apply ne
    apply subsingleton_of_countable_cover (fun A : D => A.val)
      (fun A => (small _ A.property).1.isClosed)
      (fun A T hT sub => (small _ A.property).2 T sub hT.2) hc conn
    intro x hx
    obtain ⟨A,hA,ha⟩ := mem_sUnion.mp (cover (show x ∈ C \ ⋃ i, P i from
      ⟨hx, fun m => h ⟨x,hx,m⟩⟩))
    exact ⟨⟨A,hA⟩,ha⟩
  obtain ⟨a,ha,h⟩ := ex
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  -- Give the entire remainder one extra label.
  let F : Option ι → Set X
    | none => C \ ⋃ i, P i
    | some j => P j
  have label (x : C) : ∃ k, x.val ∈ F k := by
    by_cases h : x.val ∈ ⋃ j, P j
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact ⟨some j,hj⟩
    exact ⟨none,x.property,h⟩
  choose f hf using label
  have fixed (x : C) (k) (hk : x.val ∈ F k) : f x = k := by
    have hx := hf x
    cases e : f x with
    | none =>
      rw [e] at hx
      cases k with
      | none => rfl
      | some j => exact (hx.2 (mem_iUnion.mpr ⟨j,hk⟩)).elim
    | some j =>
      rw [e] at hx
      cases k with
      | none => exact (hk.2 (mem_iUnion.mpr ⟨j,hx⟩)).elim
      | some l => exact congrArg some (unique _ x.property j l hx hk)
  have cl (k) : IsClosed {x : C | f x = k} := by
    have eq : {x : C | f x = k} = Subtype.val ⁻¹' F k := by
      ext x
      change f x = k ↔ x.val ∈ F k
      exact ⟨fun h => h ▸ hf x, fixed x k⟩
    rw [eq]
    have c : IsClosed (F k) := by
      cases k with
      | none => exact bad
      | some j => exact closed j
    exact c.preimage continuous_subtype_val
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp conn
  refine ⟨i,?_⟩
  intro y hy
  have e : f ⟨y,hy⟩ = f ⟨a,ha⟩ :=
    constant_of_countable_closed_fibers f cl isCompact_univ isConnected_univ
      (mem_univ _) (mem_univ _)
  have mem := hf ⟨y,hy⟩
  rw [e, fixed ⟨a,ha⟩ (some i) hi] at mem
  exact mem

end Tame.Continuation

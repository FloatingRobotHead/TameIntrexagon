module

public import PairAvoid
public import GridSlices
public import Tame.Obstruction
public import Tame.LineList

@[expose] public section

/-!
# Avoiding three active frame contacts at once

Each of the three constrained clocks lies in a totally disconnected
set of times.  A level of the fourth clock therefore has totally
disconnected fibers.  Slicing in that one coordinate suffices.
The three closed sets need not be the same.
-/

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

theorem three_active_cuttable (hs : w < 1/2) (P : Fin 4 → Set Space)
    (closed : ∀ k, IsClosed (P k)) (j : Fin 4) :
    let S := {x : FrameBase τ | ∀ k, k ≠ j → vertices K w x k ∈ K.activeImage (P k)}
    IsCompact S ∧ Cuttable S := by
  intro S
  have hc : IsCompact S := by
    have e : S = ⋂ k, ⋂ (_ : k ≠ j), {x : FrameBase τ | clock w x k ∈ K.activeTimes (P k)} := by
      ext x
      simp only [S,mem_setOf_eq,mem_iInter,← K.curve_mem_activeImage_iff,clock_vertices]
    rw [e]
    exact (isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_frontier.preimage (clock_continuous w k)).isCompact
  refine ⟨hc,slicing S (fun x => clock w x j) (fun _ => 0) hc
    (clock_continuous w j) continuous_const ?_ ?_⟩
  · have sub : (fun x => (clock w x j,(0:ℝ))) '' S ⊆ (univ : Set ℝ) ×ˢ {(0:ℝ)} := by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨mem_univ _,rfl⟩
    apply eq_empty_of_subset_empty
    simpa [interior_prod_eq,interior_singleton] using interior_mono sub
  intro u v T sub con x hx y hy
  apply clock_injective hs
  funext k
  by_cases hk : k = j
  · subst k
    exact (sub hx).2.1.trans (sub hy).2.1.symm
  have inc : (fun z => clock w z k) '' T ⊆ K.activeTimes (P k) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [← K.curve_mem_activeImage_iff,clock_vertices]
    exact (sub hz).1 k hk
  exact K.activeTimes_totallyDisconnected (closed k) _ inc
    (con.image _ (clock_continuous w k).continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

set_option maxHeartbeats 500000 in
/-- Each of the three contacts may come from a different member of the list. -/
theorem mixed_active_pieces (hs : w < 1/2) (L : Set (Set Space))
    (count : L.Countable) (closed : ∀ P ∈ L, IsClosed P) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧ (∀ S ∈ C, IsCompact S ∧ Cuttable S) ∧
      ∀ x : FrameBase τ, ∀ P : Fin 4 → Set Space, (∀ k, P k ∈ L) → ∀ j : Fin 4,
        (∀ k, k ≠ j → vertices K w x k ∈ K.activeImage (P k)) → x ∈ ⋃₀ C := by
  letI : Countable L := count.to_subtype
  let D (p : (Fin 4 → L) × Fin 4) :=
    {x : FrameBase τ | ∀ k, k ≠ p.2 → vertices K w x k ∈ K.activeImage (p.1 k).val}
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact three_active_cuttable (τ := τ) K hs (fun k => (p.1 k).val) (fun k => closed _ (p.1 k).property) p.2
  intro x P hP j h
  let p : (Fin 4 → L) × Fin 4 := ((fun k => ⟨P k,hP k⟩),j)
  exact mem_sUnion.mpr ⟨D p,mem_range_self p,h⟩

theorem plane_pieces (hs : w < 1/2) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧ (∀ S ∈ C, IsCompact S ∧ Cuttable S) ∧
      ∀ x : FrameBase τ, ∀ P ∈ Support.planes K ∪ rationalLines K, ∀ j : Fin 4,
        (∀ k, k ≠ j → vertices K w x k ∈ K.activeImage P) → x ∈ ⋃₀ C := by
  have rat : (rationalLines K).Countable := countable_range _
  have cl : ∀ P ∈ Support.planes K ∪ rationalLines K, IsClosed P := by
    rintro P (h | ⟨p,rfl⟩)
    · exact listed_closed h
    · exact axisLine_closed _ _
  obtain ⟨C,cc,small,cover⟩ := mixed_active_pieces (τ := τ) K hs _
    ((Support.countable_planes K).union rat) cl
  exact ⟨C,cc,small,fun x P hp => cover x (fun _ => P) (fun _ => hp)⟩

end
end Tame.Ray.Box

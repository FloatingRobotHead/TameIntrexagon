module

public import RearKey

@[expose] public section

/-!
The four spatial vertices determine both starting times and both gaps once we
restrict the first time to either closed half of the unit interval. In particular,
the projection to vertices preserves compact totally disconnected sets on each
half, including frames whose vertices all lie on one line.
-/

namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section

variable (K : Knot) {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
include ht hw hs

theorem vertices_inj_half (b : Bool) : InjOn (vertices K w) (half τ b) := by
  intro x hx y hy eq
  have lift {a c : ℝ} (e : K.curve a = K.curve c) (ac : a < c + 1) (ca : c < a + 1) : a = c :=
    within K id strictMono_id (fun _ => rfl) ac ca e
  have u : x.1.1.val = y.1.1.val := by
    apply lift (congrFun eq 0)
    all_goals
      cases b <;> simp only [half, Bool.false_eq_true,if_false,if_true,mem_setOf_eq] at hx hy <;>
        linarith [x.1.1.property.1,x.1.1.property.2,y.1.1.property.1,y.1.1.property.2]
  have v : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val := by
    apply lift (congrFun eq 2)
    all_goals linarith [x.1.2.property.1,x.1.2.property.2,y.1.2.property.1,y.1.2.property.2]
  refine Prod.ext (Prod.ext (Subtype.ext u) (Subtype.ext (by linarith))) ?_
  funext j
  have base : start x j = start y j := by cases j; exact u; exact v
  have tip : K.curve (start x j + gap w x j) = K.curve (start y j + gap w y j) := by
    cases j; exact congrFun eq 1; exact congrFun eq 3
  rw [base] at tip
  have same := lift tip (by linarith [(gap_mem hs x j).2,(gap_mem hs y j).1])
    (by linarith [(gap_mem hs y j).2,(gap_mem hs x j).1])
  have g : gap w x j = gap w y j := add_left_cancel same
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel g))

theorem vertices_thin_half (b : Bool) {A : Set (FrameBase τ)}
    (c : IsCompact A) (t : IsTotallyDisconnected A) :
    IsCompact (vertices K w '' (A ∩ half τ b)) ∧
    IsTotallyDisconnected (vertices K w '' (A ∩ half τ b)) := by
  let E := A ∩ half τ b
  have ce : IsCompact E := c.inter_right (closedHalf τ b)
  refine ⟨ce.image (vertices_continuous K w), ?_⟩
  letI : CompactSpace E := isCompact_iff_compactSpace.mp ce
  let f : E → Fin 4 → Space := fun x => vertices K w x.val
  have cf : Continuous f := (vertices_continuous K w).comp continuous_subtype_val
  have inj : Function.Injective f :=
    fun x y eq => Subtype.ext (vertices_inj_half K ht hw hs b x.property.2 y.property.2 eq)
  have im : vertices K w '' E = range f := by
    ext z
    exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩
  rw [im,(cf.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun _ sub => t _ (sub.trans inter_subset_left)


/-- Split each of a countable family of thin base sets into the two closed
halves before projecting to the physical vertices. -/
theorem vertices_thin_cover {ι : Type*} [Countable ι]
    (A : ι → Set (FrameBase τ)) (small : ∀ i, IsCompact (A i) ∧ IsTotallyDisconnected (A i)) :
    ∃ D : Set (Set (Fin 4 → Space)), D.Countable ∧
      (∀ B ∈ D, IsCompact B ∧ IsTotallyDisconnected B) ∧
      ∀ i x, x ∈ A i → vertices K w x ∈ ⋃₀ D := by
  let F (p : ι × Bool) := vertices K w '' (A p.1 ∩ half τ p.2)
  refine ⟨range F, countable_range F, ?_, ?_⟩
  · rintro _ ⟨⟨i,b⟩, rfl⟩
    exact vertices_thin_half K ht hw hs b (small i).1 (small i).2
  intro i x hx
  have side : ∃ b, x ∈ half τ b := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨b,hb⟩ := side
  exact mem_sUnion.mpr ⟨F (i,b), mem_range_self _, x, ⟨hx,hb⟩, rfl⟩

end
end Tame.Ray.Box.Rear

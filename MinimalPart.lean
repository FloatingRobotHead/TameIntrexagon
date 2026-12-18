module
public import SakumaIII

/-!
# Minimal fillings inside a prescribed collection of triangles

A filling inside a given collection can be chosen with the fewest
triangles. Within a closed collection the complementary triangles have
the same boundary. For a minimal closed collection the complement of
any nonempty filling is itself minimal.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton) (A : Finset (Fin S.e))

theorem minimal_part (D : Finset (Fin S.f))
    (existsFill : ∀ x : Vec S.e, (∑ t ∈ D, S.d₁ x t) = ∑ i ∈ A, x i) :
    ∃ B : Finset (Fin S.f), B ⊆ D ∧
      (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      (∀ C ⊆ B, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅) ∧
      ∀ C ⊂ B, ¬ (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = ∑ i ∈ A, x i) := by
  classical
  let fills (B : Finset (Fin S.f)) := ∀ x : Vec S.e,
    (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i
  let options := D.powerset.filter fills
  have yes (B) : B ∈ options ↔ B ⊆ D ∧ fills B := by simp [options]
  obtain ⟨B,hB,least⟩ := options.exists_min_image Finset.card
    ⟨D,(yes D).mpr ⟨Finset.Subset.refl _,existsFill⟩⟩
  obtain ⟨subB,fill⟩ := (yes B).mp hB
  have strict (C) (h : C ⊂ B) : ¬ fills C :=
    fun hc => (Finset.card_lt_card h).not_ge
      (least C ((yes C).mpr ⟨Finset.Subset.trans h.1 subB,hc⟩))
  refine ⟨B,subB,fill,?_,strict⟩
  intro C sub closed
  by_contra ne
  apply strict _ (Finset.sdiff_ssubset sub (Finset.nonempty_iff_ne_empty.mpr ne))
  intro x
  rw [← fill x,← Finset.sum_sdiff sub,closed x,add_zero]

variable {D B : Finset (Fin S.f)}

theorem strict_of_no_closed
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i)
    (noClosed : ∀ C ⊆ B, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅) :
    ∀ C ⊂ B, ¬ (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = ∑ i ∈ A, x i) := by
  intro C sub same
  have empty : B \ C = ∅ := by
    apply noClosed _ Finset.sdiff_subset
    intro x
    have eq := Finset.sum_sdiff (f := fun t => S.d₁ x t) sub.1
    rw [same x,fill x] at eq
    exact add_eq_right.mp eq
  obtain ⟨i,hi,hc⟩ := Finset.exists_of_ssubset sub
  exact Finset.notMem_empty i (empty ▸ Finset.mem_sdiff.mpr ⟨hi,hc⟩)

theorem dual_part (sub : B ⊆ D)
    (closed : ∀ x : Vec S.e, (∑ t ∈ D, S.d₁ x t) = 0)
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) :
    ∀ x : Vec S.e, (∑ t ∈ D \ B, S.d₁ x t) = ∑ i ∈ A, x i := by
  intro x
  have eq := Finset.sum_sdiff (f := fun t => S.d₁ x t) sub
  rw [closed x,fill x] at eq
  exact (eq_neg_of_add_eq_zero_left eq).trans (ZMod.neg_eq_self_mod_two _)

theorem dual_part_strict (sub : B ⊆ D) (ne : B.Nonempty)
    (closed : ∀ x : Vec S.e, (∑ t ∈ D, S.d₁ x t) = 0)
    (component : ∀ C ⊆ D, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅ ∨ C = D)
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) :
    (∀ x : Vec S.e, (∑ t ∈ D \ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
    (∀ C ⊆ D \ B, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅) ∧
    ∀ C ⊂ D \ B, ¬ (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = ∑ i ∈ A, x i) := by
  have dual := S.dual_part A sub closed fill
  have noClosed : ∀ C ⊆ D \ B, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅ := by
    intro C ss c
    apply (component _ (Finset.Subset.trans ss Finset.sdiff_subset) c).resolve_right
    rintro rfl
    exact (Finset.sdiff_ssubset sub ne).2 ss
  exact ⟨dual,noClosed,S.strict_of_no_closed A dual noClosed⟩

end
end WeakSakuma.Terminal.Skeleton
end

module
public import StarSkeleton

/-!
# Minimal triangle fillings

Choose a filling with the fewest triangles. A nonempty closed
subcollection could be removed without changing its boundary.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton) (A : Finset (Fin S.e))

theorem minimal_fill_strict
    (existsFill : ∃ B : Finset (Fin S.f), ∀ x : Vec S.e,
      (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) :
    ∃ B : Finset (Fin S.f),
      (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      (∀ C ⊆ B, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅) ∧
      ∀ C ⊂ B, ¬ (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = ∑ i ∈ A, x i) := by
  classical
  let fills (B : Finset (Fin S.f)) := ∀ x : Vec S.e,
    (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i
  let options := Finset.univ.filter fills
  have yes (B) : B ∈ options ↔ fills B := by simp [options]
  obtain ⟨D,hd⟩ := existsFill
  obtain ⟨B,hB,least⟩ := options.exists_min_image Finset.card ⟨D,(yes D).mpr hd⟩
  have fill := (yes B).mp hB
  have strict (C) (h : C ⊂ B) : ¬ fills C :=
    fun hc => (Finset.card_lt_card h).not_ge (least C ((yes C).mpr hc))
  refine ⟨B,fill,?_,strict⟩
  intro C sub closed
  by_contra ne
  apply strict _ (Finset.sdiff_ssubset sub (Finset.nonempty_iff_ne_empty.mpr ne))
  intro x
  rw [← fill x,← Finset.sum_sdiff sub,closed x,add_zero]

theorem minimal_fill
    (existsFill : ∃ B : Finset (Fin S.f), ∀ x : Vec S.e,
      (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) :
    ∃ B : Finset (Fin S.f),
      (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      ∀ C ⊆ B, (∀ x : Vec S.e, (∑ t ∈ C, S.d₁ x t) = 0) → C = ∅ := by
  obtain ⟨B,h,empty,_⟩ := S.minimal_fill_strict A existsFill
  exact ⟨B,h,empty⟩

end
end WeakSakuma.Terminal.Skeleton
end

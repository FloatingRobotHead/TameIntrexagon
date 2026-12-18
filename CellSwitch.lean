module

public import Tame.Stability

@[expose] public section

/-!
# Replacing finitely many arcs one at a time

A move for one index preserves both the original and replacement sets
at every other index. Induction therefore transports all the original
sets to their replacements by a single ambient homeomorphism.
-/
namespace Tame

theorem switch_cells {ι : Type} [Fintype ι] (S T : ι → Set Space)
    (moves : ∀ i, ∃ H : Space ≃ₜ Space,
      (∀ U : Set Space, AmbientIsotopic U (H '' U)) ∧ H '' (S i) = T i ∧
      ∀ j, j ≠ i → H '' (S j) = S j ∧ H '' (T j) = T j) :
    ∃ H : Space ≃ₜ Space, (∀ U : Set Space, AmbientIsotopic U (H '' U)) ∧
      ∀ i, H '' (S i) = T i := by
  classical
  have step (s : Finset ι) :
      ∃ H : Space ≃ₜ Space, (∀ U : Set Space, AmbientIsotopic U (H '' U)) ∧
        ∀ i, H '' (S i) = if i ∈ s then T i else S i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl _,fun U => ?_,fun i => ?_⟩
      · simpa using AmbientIsotopic.refl U
      · simp
    | @insert i s fresh ih =>
      obtain ⟨F,iso,act⟩ := ih
      obtain ⟨G,motion,replace,keep⟩ := moves i
      have comp (U : Set Space) : (F.trans G) '' U = G '' (F '' U) :=
        (Set.image_image G F U).symm
      refine ⟨F.trans G,fun U => ?_,fun j => ?_⟩
      · rw [comp]
        exact (iso U).trans (motion _)
      rw [comp,act]
      by_cases e : j = i
      · subst j
        simpa [fresh] using replace
      simp only [Finset.mem_insert,e,false_or]
      split
      · exact (keep j e).2
      exact (keep j e).1
  obtain ⟨H,h,a⟩ := step Finset.univ
  exact ⟨H,h,fun i => by simpa using a i⟩

end Tame

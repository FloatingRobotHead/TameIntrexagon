module

public import PairGraph

@[expose] public section

/-! Extend both sheets by their common endpoints outside the active heights. -/
namespace Tame.PairArc
open Set Function

theorem lift_graph (u : ℝ → E) (cu : Continuous u) (per : Periodic u 1)
    (inj : Set.InjOn (Prod.snd ∘ u) (Ico 0 1)) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      (∀ t, f t ≠ g t ↔ t ∈ Ioo (-1:ℝ) 1) ∧ Motion (range u) (curve f g) := by
  obtain ⟨f,g,cf,cg,neg,pos,ne,m⟩ := shear_graph u cu per inj
  let p (t : ℝ) := max (-1:ℝ) (min t 1)
  have cp : Continuous p := by unfold p; fun_prop
  have pe (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : p t = t := by
    unfold p
    rw [min_eq_left ht.2,max_eq_right ht.1]
  refine ⟨f ∘ p,g ∘ p,cf.comp cp,cg.comp cp,?_,?_⟩
  · intro t
    simp only [comp_apply]
    constructor
    · intro h
      constructor
      · by_contra! bad
        exact h (by rw [show p t = -1 from max_eq_left ((min_le_left _ _).trans bad),neg])
      · by_contra! bad
        exact h (by rw [show p t = 1 by unfold p; rw [min_eq_right bad,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)],pos])
    intro ht
    rw [pe _ (Ioo_subset_Icc_self ht)]
    exact ne _ ht
  suffices curve (f ∘ p) (g ∘ p) = curve f g by rwa [this]
  ext z
  change (_ ∧ (z.2 = f (p z.1) ∨ z.2 = g (p z.1))) ↔ _
  constructor
  · rintro ⟨hz,h⟩
    rw [pe _ hz] at h
    exact ⟨hz,h⟩
  rintro ⟨hz,h⟩
  exact ⟨hz,by rw [pe _ hz]; exact h⟩

end Tame.PairArc

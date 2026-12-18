module

public import SignExclude

@[expose] public section

/-!
# Positive directions close to the axis of the nearer color

When the first angular index is zero, the other coefficient is
positive too. Then it determines the partner for a marker before Q.
For positive first index the earlier opposite-pair table applies.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {I : Set Space} {rev : Bool}
    {p : Fin 5 → ℝ}

theorem axis_partner {j : Fin 6} (ij : 0 < j)
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < Model.orient j * (H (K.curve x) - d)) :
    ∀ v : Fin 5 → ℝ, v (slot j) = p (slot j) →
      Partner true (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4) := by
  intro v hv
  fin_cases j <;> simp at ij
  all_goals simp [slot, Model.orient, neg_sub, sub_pos] at sj hv
  all_goals rw [hv]
  · exact Or.inl sj
  · exact Or.inr (Or.inr (Or.inl sj))
  · exact Or.inr (Or.inl sj)
  · exact Or.inl sj
  · exact Or.inr (Or.inr (Or.inr sj))

theorem sign_axis_exclude {i j : Fin 6}
    (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) (nw : ¬ (i = 2 ∧ j = 3))
    (si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < Model.orient i * (H (K.curve x) - d))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)),
      0 < (if i = 0 then Model.orient j else -Model.orient j) * (H (K.curve x) - d))
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : ∀ M, H M ≠ d → Approximable K H d M p (slot i) (slot j))
    (start : i = 1 → ∃ x ∈ uIoo (p 0) (p 2), H (K.curve x) < d)
    (ending : ArmEnd K H d I (!rev))
    (turn : if rev then p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1
      else p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1)
    (first : K.curve (p 0) ∈ I) (last : K.curve (p 2) ∉ I) : False := by
  have t : if !rev then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1
      else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1 := by
    cases rev <;> exact turn
  obtain ⟨⟨m,loc,pos⟩,near⟩ := ending _ _ _ t last first
  by_cases h : i = 0
  · subst i
    simp only [if_true] at sj
    have partner := axis_partner (p := p) (H := H) (K := K) (d := d) ij sj
    have neg : ∃ᶠ x in 𝓝 (p 1), H (K.curve x) < d := by
      simpa [slot,Model.orient,neg_sub,sub_pos] using si
    rcases near neg with ⟨y,hy,py⟩ | ⟨plus,far⟩
    · rw [uIoo_comm] at hy
      refine no ((ap _ py.ne').test (b := true) (ord.before hy) py ?_)
      intro v vi vj
      exact Or.inl ⟨by rw [show v 1 = p 1 from vi]; exact neg,partner v vj⟩
    · exact no (Approximable.split_test (b := true) (j := slot j)
        (ap _ pos.ne') ord plus far partner)
  simp only [if_neg h] at sj
  rcases sign_table (h := fun x => H (K.curve x)) (p := p) (d := d) ij na nw si sj with
    ⟨eq,_⟩ | pair | ⟨eq,pair⟩
  · exact h eq
  · rw [uIoo_comm] at loc
    exact exclude_paired no ord (ap _ pos.ne') m loc pos pair
  · obtain ⟨x,hx,neg⟩ := start eq
    have flip : Approximable K (-H) (-d) (K.curve x) p (slot i) (slot j) := by
      intro U hu
      obtain ⟨v,hv,vi,vj,plane,strict⟩ := ap _ neg.ne U hu
      exact ⟨v,hv,vi,vj,fun b => congrArg Neg.neg (plane b),strict⟩
    exact exclude_paired no ord flip x hx (neg_lt_neg neg) pair

end Tame.Ray.Box

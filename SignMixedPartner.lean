module

public import SignMixed

@[expose] public section

/-!
# On a mixed arm the nearer hit has no negative angular partner

At a negative Q the final positive end rules the partner out.
At a positive Q apply the initial-end argument with reversed height.
This applies also when both signs occur at Q.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle

theorem mixed_partner_exclude {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    {I J : Set Space} {rev : Bool} {p : Fin 5 → ℝ} {j : Fin 6}
    (ij : 0 < j)
    (si : (∃ᶠ x in 𝓝 (p 1), H (K.curve x) < d) ∨ (∃ᶠ x in 𝓝 (p 1), d < H (K.curve x)))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < -Model.orient j * (H (K.curve x) - d))
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : ∀ M, H M ≠ d → Approximable K H d M p 1 (slot j))
    (initial : ArmEnd K (-H) (-d) I (!rev)) (ending : ArmEnd K H d J rev)
    (turn : if rev then p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1
      else p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1)
    (first : K.curve (p 0) ∈ I) (last : K.curve (p 2) ∈ J)
    (outside : K.curve (p 0) ∉ J) (away : K.curve (p 2) ∉ I) : False := by
  rcases si with neg | pos
  · refine sign_table_exclude ij (by simp) (by simp) ?_ sj no ord ap (by simp)
      ending turn outside last
    simpa [slot,Model.orient,neg_sub,sub_pos] using neg
  · have other : ∀ M, (-H) M ≠ -d → Approximable K (-H) (-d) M p 1 (slot j) := by
      intro M off U hu
      obtain ⟨v,hv,vi,vj,plane,strict⟩ := ap M (fun h => off (congrArg Neg.neg h)) U hu
      exact ⟨v,hv,vi,vj,fun b => congrArg Neg.neg (plane b),strict⟩
    refine sign_axis_exclude ij (by simp) (by simp) ?_ ?_ no ord other (by simp)
      initial turn first away
    · simpa [slot,Model.orient,sub_pos] using pos
    · simp only [if_true]
      exact sj.mono fun x hx => by
        change 0 < Model.orient j * (-H (K.curve x) - -d)
        linarith only [hx]

end Tame.Ray.Box

module

public import ArrayEnds

@[expose] public section

/-!
# Discarding finitely many isolated points

A preconnected set with at least two points cannot leave a closed
set at just finitely many points. Each such point would be isolated.
-/
namespace Tame.Ray.Box
open Set

theorem connected_finite {I S : Set Space} (conn : IsPreconnected I)
    (non : ¬ I.Subsingleton) (closed : IsClosed S) (f : (I \ S).Finite) : I ⊆ S := by
  intro x hx
  by_contra out
  let B := S ∪ ((I \ S) \ {x})
  have cb : IsClosed B := closed.union f.diff.isClosed
  have rest {y : Space} (hy : y ∈ I) (ne : y ≠ x) : y ∈ B := by
    by_cases e : y ∈ S
    · exact Or.inl e
    exact Or.inr ⟨⟨hy,e⟩,ne⟩
  have cover : I ⊆ {x} ∪ B := by
    intro y hy
    by_cases e : y = x
    · exact Or.inl e
    exact Or.inr (rest hy e)
  have miss : x ∉ B := fun m => m.elim out (fun z => z.2 rfl)
  have all (y : Space) (hy : y ∈ I) : y = x := by
    by_contra ne
    obtain ⟨z,_,hz,hb⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_singleton cb cover
      ⟨x,hx,rfl⟩ ⟨y,hy,rest hy ne⟩
    exact miss ((show z = x from hz) ▸ hb)
  exact non (fun a ha b hb => (all a ha).trans (all b hb).symm)

end Tame.Ray.Box

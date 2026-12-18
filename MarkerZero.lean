module

public import MarkerNeighborhood

@[expose] public section

/-!
# A boundary contact approachable from below

Connectedness supplies the required zero even when the set of zeros
contains an interval, or separates infinitely many negative pieces.
-/
namespace Tame.Triangle
open Set Filter Topology

theorem negative_boundary {h : ℝ → ℝ} {d m x : ℝ} (ch : Continuous h)
    (pos : d < h m) (neg : h x < d) :
    ∃ z ∈ uIoo m x, h z = d ∧ (∃ᶠ w in 𝓝 z, h w < d) := by
  let N := {z | h z < d}
  let A := {z | d ≤ h z}
  have cover : uIcc m x ⊆ A ∪ closure N := by
    intro z _
    rcases le_or_gt d (h z) with a|b
    · exact Or.inl a
    exact Or.inr (subset_closure (show z ∈ N from b))
  have clo : IsClosed A := isClosed_le continuous_const ch
  have left : (uIcc m x ∩ A).Nonempty := ⟨m,left_mem_uIcc,pos.le⟩
  have right : (uIcc m x ∩ closure N).Nonempty :=
    ⟨x,right_mem_uIcc,subset_closure (show x ∈ N from neg)⟩
  obtain ⟨z,hz,lo,cl⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_uIcc (a := m) (b := x)) A
      (closure N) clo isClosed_closure cover left right
  have sub : closure N ⊆ {z | h z ≤ d} := by
    apply closure_minimal _ (isClosed_le ch continuous_const)
    exact fun z hz => le_of_lt (show h z < d from hz)
  have eq : h z = d := le_antisymm (sub cl) lo
  have zm : z ≠ m := fun e => pos.ne' (e ▸ eq)
  have zx : z ≠ x := fun e => neg.ne (e ▸ eq)
  refine ⟨z,?_,eq,mem_closure_iff_frequently.mp cl⟩
  rcases mem_uIcc.mp hz with a|a
  · exact mem_uIoo_of_lt (a.1.lt_of_ne zm.symm) (a.2.lt_of_ne zx)
  exact mem_uIoo_of_gt (a.1.lt_of_ne zx.symm) (a.2.lt_of_ne zm)

end Tame.Triangle

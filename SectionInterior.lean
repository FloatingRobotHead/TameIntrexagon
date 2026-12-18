module

public import ArrayEnds

@[expose] public section

/-!
# Interior points of a connected section

A continuous choice of parameter takes every value between two
section coordinates. Parameters strictly between them therefore
belong to the interior of the preimage and cannot be active.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

theorem part_interior {K : Knot} {P : Set Space} {f : Space → ℝ} {x : ℝ}
    {S : Set Space} (conn : IsPreconnected S) (sb : S ⊆ range K.curve ∩ P)
    (cf : ContinuousOn f (range K.curve ∩ P))
    (coords : ∀ s : ℝ, K.curve s ∈ P →
      x < f (K.curve s) ∧ f (K.curve s) < x+1 ∧
      K.curve (f (K.curve s)) = K.curve s ∧ ∃ z : ℤ, f (K.curve s) = s + z)
    {r s t : ℝ} (hr : K.curve r ∈ S) (hs : K.curve s ∈ P) (ht : K.curve t ∈ S)
    (lo : f (K.curve r) < f (K.curve s)) (hi : f (K.curve s) < f (K.curve t)) :
    K.curve s ∉ K.activeImage P := by
  have sub : Ioo (f (K.curve r)) (f (K.curve t)) ⊆ K.curve ⁻¹' P := by
    intro u hu
    obtain ⟨y,hy,eq⟩ := conn.intermediate_value hr ht (cf.mono sb) ⟨hu.1.le,hu.2.le⟩
    obtain ⟨⟨v,rfl⟩,hv⟩ := sb hy
    rw [← eq,mem_preimage,(coords v hv).2.2.1]
    exact hv
  rw [← (coords s hs).2.2.1,K.curve_mem_activeImage_iff]
  intro active
  exact active.2 (interior_maximal sub isOpen_Ioo ⟨lo,hi⟩)

end
end Tame.Ray.Box

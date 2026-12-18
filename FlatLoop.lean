module
public import Triangulate

/-! # A closed polygon marked on a triangulated source disk -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Tower
noncomputable section

structure FlatLoop (γ : T → StandardDisk) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ StandardDisk
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  marked : ∃ W : Set V, ∀ x, e x ∈ range γ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range γ → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] FlatLoop.finite

namespace FlatLoop
variable {γ : T → StandardDisk} (D : FlatLoop γ)

def star (i : D.V) : Set StandardDisk := {x | 0 < (D.e.symm x).val i}

theorem in_star_iff (x : StandardDisk) (i : D.V) :
    x ∈ D.star i ↔ (D.e.symm x).val i ≠ 0 :=
  ⟨fun h => (show 0 < (D.e.symm x).val i from h).ne',
    fun h => lt_of_le_of_ne (D.K.nonneg _ (D.e.symm x).property i) (Ne.symm h)⟩

theorem star_nonempty (i : D.V) : (D.star i).Nonempty := by
  obtain ⟨x,h⟩ := D.vertices i
  exact ⟨D.e x,by change 0 < (D.e.symm (D.e x)).val i; rwa [D.e.symm_apply_apply]⟩

end FlatLoop
end
end WeakSakuma
end

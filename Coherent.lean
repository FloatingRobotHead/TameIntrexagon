module
public import DoubleBlocks

/-!
# Coherent signs on triples of vertices

Only the signs, and not the sizes of the oriented areas, enter
the construction of the crossing tubes.
-/
@[expose] public section
namespace WeakSakuma.Position
open Tower
open scoped Classical
noncomputable section

structure Orientation (V : Type) where
  mag : V → V → V → ℝ
  swap : ∀ i j k, mag i k j = -mag i j k
  cycle : ∀ i j k, mag j k i = mag i j k

namespace Orientation
variable {V : Type} [Fintype V]
structure Coherent (u : Orientation V) (K : Tower.Complex V) : Prop where
  ne : ∀ {i j k : V}, i ≠ j → i ≠ k → j ≠ k → present K {i,j,k} → u.mag i j k ≠ 0
  adj : ∀ {i j k l : V}, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
    present K {i,j,k} → present K {i,j,l} → u.mag i j k * u.mag i j l < 0

end Orientation
end
end WeakSakuma.Position
end

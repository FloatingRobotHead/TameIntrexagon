module
public import LocalCrossing

/-!
# A product chart through the crossing axes

The chart need only realize the two source annuli as its coordinate
axes. Its size and encounters with the rest of the source are unrestricted.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology

structure CrossingPatch {X : Type*} [TopologicalSpace X] (f : StandardDisk → X)
    (γ η : T → StandardDisk) where
  A : T × I → StandardDisk
  B : T × I → StandardDisk
  ea : IsEmbedding A
  eb : IsEmbedding B
  centerA : range (fun s => A (s,halfLevel)) = range γ
  centerB : range (fun s => B (s,halfLevel)) = range η
  j : T × I × I → X
  ej : IsEmbedding j
  hor : ∀ s u, j (s,u,halfLevel) = f (A (s,u))
  vert : ∀ s v, j (s,halfLevel,v) = f (B (s,v))

end WeakSakuma
end

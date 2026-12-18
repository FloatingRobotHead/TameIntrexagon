module

public import Tame.TriangleTest
public import ArcRealize

@[expose] public section
namespace Tame.Hull
abbrev Six := Fin 6 → Space
def Order6 (f : Fin 6 → Fin 6) : Prop :=
  (∀ i, f i = i + f 0) ∨ (∀ i, f i = -i + f 0)
end Tame.Hull

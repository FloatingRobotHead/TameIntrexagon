module
public import SetBoundary
public import RecognizeDisk
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare
noncomputable section
def BoxForm (g : Box → R3) : Prop :=
  ∃ d : Plane → R3, Formulas slab d ∧ ∀ x : Box, d x.val = g x

def SideForm (g : Side → R3) : Prop :=
  ∃ d : Plane → R3, Formulas slab d ∧ ∀ x : Side, d (x.val,-1) = g x

def PLFace {X : Type} [TopologicalSpace X] (q : X → R3) (U B : Set X) : Prop :=
  ∃ f : Box → X, IsClosedEmbedding f ∧ range f = U ∧ range (f ∘ edge) = B ∧ BoxForm (q ∘ f)

def SimplexForm (g : Simplex → R3) : Prop :=
  ∃ d : Plane → R3, Formulas slab d ∧ ∀ x : Simplex, d x.val = g x

end
end WeakSakuma.Terminal
end

module
public import TerminalEuler
public import SurfaceGlue
public import Piece
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

def cells (A : Finset (Fin S.sk.f)) : Set (Set V) :=
  {s | s.Nonempty ∧ ∃ t ∈ A, s ⊆ (↑(S.T t).val : Set V)}
def lines (E : Finset (Fin S.sk.e)) : Set (Set V) :=
  {s | s.Nonempty ∧ ∃ i ∈ E, s ⊆ (↑(S.E i).val : Set V)}
abbrev border (A : Finset (Fin S.sk.f)) := S.lines (S.sk.faceBoundary A)
def regular (A : Finset (Fin S.sk.f)) : Prop :=
  ∀ v : V, ((S.sk.faceBoundary A).filter fun i => v ∈ (S.E i).val).card ≤ 2
def tips (E : Finset (Fin S.sk.e)) : Set (Set V) :=
  {s | ∃ v : V, s = {v} ∧ (E.filter fun i => v ∈ (S.E i).val).card = 1}

end
end WeakSakuma.Terminal.Numbered
end

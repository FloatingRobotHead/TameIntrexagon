module
public import OrientedFaces
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

def dot (a b : R3) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def Tangent (x A : V → ℝ) : Prop := (∑ i, A i) = 0 ∧ (∀ i, x i = 0 → A i = 0)

def Positive (u : Orientation V) (v : V → R3) (S : Finset V) (A : V → ℝ) : Prop :=
  0 < dot (normalAt u v S) (combine v A)

def Frame (u : Orientation V) (v : V → R3) (S T : Finset V) (x F : Coords V) : Prop :=
  Tangent x.1 F.1 ∧ Tangent x.2 F.2 ∧ Positive u v T F.1 ∧ Positive u v S F.2

end
end WeakSakuma.Position
end

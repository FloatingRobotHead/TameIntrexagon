module
public import TriangleMap

/-! # Ordered pairs of barycentric coordinates of a double point -/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

def supported (S : Finset V) (x : V → ℝ) : Prop := ∀ i ∉ S, x i = 0
def present (K : Tower.Complex V) (S : Finset V) : Prop :=
  ∃ x ∈ K.points, ∀ i ∈ S, x i ≠ 0

def combine (v : V → R3) (x : V → ℝ) : R3 := ∑ i, x i • v i

def facePair (K : Tower.Complex V) (v : V → R3) (S T : Finset V) :
    Set ((V → ℝ) × (V → ℝ)) :=
  {z | z.1 ∈ K.core S ∧ z.2 ∈ K.core T ∧ combine v z.1 = combine v z.2}

def pairCoords {K : Tower.Complex V} (e : StandardDisk ≃ₜ ↥K.points)
    (z : StandardDisk × StandardDisk) := ((e z.1).val, (e z.2).val)

def doubleCoords {K : Tower.Complex V} {X : Type} (e : StandardDisk ≃ₜ ↥K.points)
    (g : StandardDisk → X) := pairCoords e '' collisions g

def admissible (K : Tower.Complex V) (W : Set V) (S T : Finset V) : Prop :=
  present K S ∧ present K T ∧ (↑S : Set V) ⊆ W ∧ (↑T : Set V) ⊆ W ∧
  Disjoint S T ∧ S.card ≤ 3 ∧ T.card ≤ 3
end
end WeakSakuma.Position
end

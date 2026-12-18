module
public import Statement

/-!
# Rectangles and successive affine trapezoids
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section

def rectRim (l r b t : ℝ) : Set Plane :=
  {p | l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t ∧
    (p.1 = l ∨ p.1 = r ∨ p.2 = b ∨ p.2 = t)}

def CellStep (d : Plane → R3) (l r b t : ℝ) (x y : Plane) : Prop :=
  b ≤ x.1 ∧ b ≤ x.2 ∧ x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ y.1 ≤ t ∧ y.2 ≤ t ∧
  ∃ c i j : R3, ∀ p ∈ convexHull ℝ ({(l,y.1),(l,x.1),(r,x.2),(r,y.2)} : Set Plane),
    d p = c + p.1 • i + p.2 • j

def SlabStep (d : Plane → R3) (l r b t : ℝ) (u v : ℝ) : Prop :=
  l ≤ u ∧ u < v ∧ v ≤ r ∧ Relation.ReflTransGen (CellStep d u v b t) (b,b) (t,t)

end
end WeakSakuma
end

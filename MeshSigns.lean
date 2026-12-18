module
public import TerminalCells

/-!
# Affine signs and support bounds in a finite triangulation

Each vertex in the support of a point satisfies every weak sign
condition that holds at the point. A cover by hulls of at most k
points gives the same bound on the size of every support.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set
noncomputable section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {J : Type} [Fintype J] (A : FiniteCells X J)

theorem vertex_label (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0) :
    A.label (A.realize x) ⊆ A.label (A.center i) := by
  obtain ⟨j,_,eq,small⟩ := A.point_label (u := x.val) x.property
  change A.label (A.point x.val) ⊆ _
  rw [eq,A.center_label]
  exact small i hi

theorem vertex_sign (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0)
    (p : AffineTest X) (hp : p ∈ Set.range A.test) (hx : 0 ≤ p.eval (A.realize x)) :
    0 ≤ p.eval (A.center i) := by
  obtain ⟨j,rfl⟩ := hp
  exact (A.sub_iff.mp (A.vertex_label x i hi)).1 j hx

theorem vertex_nonpos (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0)
    (p : AffineTest X) (hp : p ∈ Set.range A.test) (hx : p.eval (A.realize x) ≤ 0) :
    p.eval (A.center i) ≤ 0 := by
  obtain ⟨j,rfl⟩ := hp
  exact (A.sub_iff.mp (A.vertex_label x i hi)).2 j hx

theorem dim_from_hulls {k : ℕ} (h : FiniteHulls A.region k) (x : A.V → ℝ)
    (hx : x ∈ A.K.points) : ({i | x i ≠ 0} : Set A.V).ncard ≤ k := by
  have sat : ∀ y ∈ A.region, ∀ z, A.label y ⊆ A.label z → z ∈ A.region :=
    fun y hy z s => A.saturated y hy z (A.sub_iff.mp s).1 (A.sub_iff.mp s).2
  exact A.cover_dim h sat hx (A.point_in_region hx)

end
end WeakSakuma.FiniteCells
end

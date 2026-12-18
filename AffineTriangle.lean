module
public import TerminalCells
public import PolyImage
public import MeshSigns

/-!
# Barycentric formulas on a refinement

A linear map commutes with the realization of the sign-face complex.
For a single affine formula the constant term is preserved by the
unit total mass of the coordinates.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
noncomputable section
variable {J : Type} [Fintype J]

theorem map_realize {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : FiniteCells X J) (L : X →ₗ[ℝ] R3) (x : ↥A.K.points) :
    L (A.realize x) = Position.affine (L ∘ A.center) x := by
  simp only [realize,Function.comp_apply,point,map_sum,map_smul,Position.affine]

theorem apply_piece (A : FiniteCells Plane J) (f : Plane → R3) (x : ↥A.K.points)
    (c a b : R3) (h : f (A.realize x) = c + (A.realize x).1 • a + (A.realize x).2 • b)
    (h' : ∀ i, x.val i ≠ 0 → f (A.center i) = c + (A.center i).1 • a + (A.center i).2 • b) :
    f (A.realize x) = Position.affine (f ∘ A.center) x := by
  let L := (LinearMap.fst ℝ ℝ ℝ).smulRight a + (LinearMap.snd ℝ ℝ ℝ).smulRight b
  have eval (z : Plane) : L z = z.1 • a + z.2 • b := rfl
  rw [h,add_assoc,← eval,A.map_realize]
  have mass : c = ∑ i, x.val i • c := by
    rw [← Finset.sum_smul,A.K.total _ x.property,one_smul]
  unfold Position.affine
  calc
    _ = (∑ i, x.val i • c) + ∑ i, x.val i • L (A.center i) := congrArg (· + _) mass
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : x.val i = 0
      · simp [e]
      rw [← smul_add,eval,Function.comp_apply,h' i e,add_assoc]

theorem linear_refine {V : Type} [Fintype V] (A : FiniteCells (V → ℝ) J)
    (v : V → R3) (x : ↥A.K.points) :
    ∑ i, A.realize x i • v i =
      Position.affine (fun j => ∑ i, A.center j i • v i) x := by
  let L : (V → ℝ) →ₗ[ℝ] R3 := ∑ i, (LinearMap.proj i).smulRight (v i)
  simpa only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Function.comp_def] using A.map_realize L x

end
end WeakSakuma.FiniteCells
end

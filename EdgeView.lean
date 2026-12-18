module
public import ArrInj
public import ArrSurj
public import ArrDim
public import ArrFrontier

/-!
# Looking along an edge of the affine arrangement
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

def vec (i w : A.V) := A.center w - A.center i
def mid (i w : A.V) := (1/2:ℝ) • (A.center i + A.center w)
def dir (i : A.V) (q : R3 →ₗ[ℝ] Plane) (p : A.V → ℝ) :=
  q (A.point p - (∑ j, p j) • A.center i)

end
end WeakSakuma.Arrangement
end

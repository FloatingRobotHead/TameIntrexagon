module

public import HitTargets
public import HitField
public import SweepConeDef

@[expose] public section

/-!
# Interchanging two counted hits over a common frame

The projection to the four spatial vertices forgets the representative
at the annulus seam.  Signs on the curve depend only on the spatial
point, even when the times before and after a splice differ by a period.
-/
namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

def Spliced (A : ScaleArray K L) : Prop :=
  ∀ {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool) (z w : (A.test m n k).S),
    (A.test m n k).base z = (A.test m n k).base w →
    ∃ q : (A.test m n k).S,
      (A.test m n k).base q = (A.test m n k).base z ∧
      A.mark q (!rev) = A.mark z (!rev) ∧ A.mark q rev = A.mark w rev ∧
      A.hitPoint (!rev) q = A.hitPoint (!rev) z ∧ A.hitPoint rev q = A.hitPoint rev w ∧
      (∀ (i : Fin 6), i ≠ sweepAxis rev → ∀ s : ℝ,
        (A.test m n k).side E.H E.d q.val i s ↔ (A.test m n k).side E.H E.d z.val i s) ∧
      (∀ s : ℝ, (A.test m n k).side E.H E.d q.val (sweepAxis rev) s ↔
        (A.test m n k).side E.H E.d w.val (sweepAxis rev) s)

def RaySmall (A : ScaleArray K L) : Prop :=
  ∀ m n k, 2 * (A.test m n k).η < (A.R 0).σ / 8

end
end Tame.Ray.Box.ScaleArray

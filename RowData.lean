module

public import ScaleArray
public import ShapeBoundary

@[expose] public section

/-! Recorded parameters for a fixed outer and middle index. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

abbrev test (m n k : ℕ) := A.R (cell m n k)

def clock6 {m n k : ℕ} (z : (A.test m n k).S) :=
  timesOf (A.test m n k).hw (A.test m n k).hs z.val

def factor (t : Fin 6 → ℝ) (r : ℝ) :=
  1 + r / max (A.R 0).c ‖K.curve (t 3) - K.curve (t 0)‖

def mark {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :=
  (A.test m n k).value i z.val

def Signed {m n k : ℕ} (E : PlaneEquation A.P) (a other : ℝ) (i j : Fin 6)
    (z : (A.test m n k).S) : Prop :=
  (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) ∧
    i < j ∧ (A.test m n k).side E.H E.d z.val i (a * Model.orient i) ∧
    (A.test m n k).side E.H E.d z.val j (other * Model.orient j)

structure Cluster (m n : ℕ) (E : PlaneEquation A.P) (a other : ℝ) where
  z : ∀ k, (A.test m n k).S
  φ : ℕ → ℕ
  mono : StrictMono φ
  i : Fin 6
  j : Fin 6
  signed : ∀ k, A.Signed E a other i j (z (φ k))
  t : Fin 6 → ℝ
  r : Bool → ℝ
  ct : Tendsto (fun k => A.clock6 (z (φ k))) atTop (𝓝 t)
  cr : ∀ u, Tendsto (fun k => A.mark (z (φ k)) u) atTop (𝓝 (r u))
  x : FrameBase (A.R 0).τ
  l : LineParam
  cx : Tendsto (fun k => atZero A.control.toSeries (cell m n (φ k)) (z (φ k))) atTop (𝓝 x)
  cl : Tendsto (fun k => wz K (A.test m n (φ k)).hw (A.test m n (φ k)).hs
    (z (φ k)).val.1) atTop (𝓝 l)
  front : (x.2 false).val = 0
  rear : (x.2 true).val ∈ Ioo (0:ℝ) 1
  W : vertices K 0 x 2 ∈ through K l
  Z : vertices K 0 x 3 ∈ through K l
  boundary : (∀ u, vertices K 0 x u ∈ through K l) → Rear.BoundaryStraddling K L x l

end
end Tame.Ray.Box.ScaleArray

module

public import ReflectCone

@[expose] public section

/-!
# Realizing corrected heights by ray displacement

The frame coordinates used to compute the samples and levels stay fixed.
Only the affine evaluation at a sample uses the four corrected heights.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Corrections := Fin 4 → Space → ℝ

def correctedFrame (n : Space) (r : Corrections) (v : FourPoints) : FourPoints :=
  fun i => v i + r i (v i) • n

theorem correctedFrame_cont (n : Space) {r : Corrections} (cr : ∀ i, Continuous (r i)) :
    Continuous (correctedFrame n r) := continuous_pi fun i =>
  (continuous_apply i).add (((cr i).comp (continuous_apply i)).smul continuous_const)

def shiftFrame (n : Space) (r : Corrections) (i : Bool) (x : FrameBase D.τ) (s : ℝ) :=
  let v := vertices K D.w x
  let q := nominal D.c D.μ D.κ i v s + D.E i x s
  evalFrame (correctedFrame n r v) D.p q - evalFrame v D.p q

theorem shiftFrame_cont (n : Space) {r : Corrections} (cr : ∀ i, Continuous (r i)) (i : Bool) :
    Continuous (D.shiftFrame n r i).uncurry := by
  have cv : Continuous (fun t : FrameBase D.τ × ℝ => vertices K D.w t.1) :=
    (vertices_continuous K D.w).comp continuous_fst
  have cq := ((continuous_nominal D.hc D.μ D.κ i).comp
    (cv.prodMk continuous_snd)).add (D.ce i)
  have result := ((continuous_evalFrame D.p).comp
    (((correctedFrame_cont n cr).comp cv).prodMk cq)).sub
      ((continuous_evalFrame D.p).comp (cv.prodMk cq))
  convert result using 1
  funext z
  rfl

theorem shiftFrame_seam (n : Space) (r : Corrections)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u)) (i : Bool)
    (d : Icc D.τ (1-D.τ)) (u : Bool → Time) :
    D.shiftFrame n r i (topEdge d,u) = D.shiftFrame n r i (bottom d,u) := by
  funext s
  simp only [shiftFrame,vertices_seam,seam]

def adjustedRay (n : Space) (r : Corrections) (i : Bool) (x : FrameBase D.τ) (s : ℝ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x s + D.shiftFrame n r i x s

def addHeight (r : Corrections) : Fin 6 → Space → ℝ :=
  ![fun _ => 0,r 1,r 3,r 2,r 0,fun _ => 0]

def heights {P : Set Space} (A : PlaneEquation P) (r : Corrections) (z : TestPoint D.τ)
    (k : Fin 6) :=
  let y := K.curve (D.time z k)
  A.H y - A.d + addHeight r k y

def adjustedSix (n : Space) (r : Corrections) (z : TestPoint D.τ) : Fin 6 → Space :=
  let v := correctedFrame n r (vertices K D.w z.1)
  ![v 0,v 1,travel K (z.1.1,z.2.1),v 2,v 3,travel K (z.1.1,z.2.2.1)]

theorem heights_eq {P : Set Space} (A : PlaneEquation P) (r : Corrections)
    (z : TestPoint D.τ) (k : Fin 6) :
    A.H (D.adjustedSix A.n r z (modelToCyclic k)) - A.d = D.heights A r z k := by
  have eq : D.adjustedSix A.n r z (modelToCyclic k) = K.curve (D.time z k) +
      addHeight r k (K.curve (D.time z k)) • A.n := by
    fin_cases k
    · change travel K (z.1.1,z.2.1) = travel K (z.1.1,z.2.1) + (0:ℝ) • A.n
      rw [zero_smul,add_zero]
    · rfl
    · rfl
    · rfl
    · rfl
    change travel K (z.1.1,z.2.2.1) = travel K (z.1.1,z.2.2.1) + (0:ℝ) • A.n
    rw [zero_smul,add_zero]
  rw [eq,map_add,map_smul,smul_eq_mul,A.normalized,mul_one,add_sub_right_comm]
  rfl

theorem adjustedRay_eq {x : TestPoint D.τ} (real : D.Real x) (strict : D.strict x) :
    ∀ᶠ z in 𝓝 x, ∀ (n : Space) (r : Corrections) (i : Bool),
      D.adjustedRay n r i z.1 (D.value i z) =
        evalFrame (correctedFrame n r (vertices K D.w z.1)) D.p (D.sample i z) := by
  filter_upwards [StrictAt.eventually_pair strict D.ht D.hc D.he D.ce real]
    with z eq n r i
  cases i <;> simp only [adjustedRay,shiftFrame,value,sample,Bool.false_eq_true,if_false,
    if_true,eq.1,eq.2,add_sub_cancel]

end
end Tame.Ray.Box.ConeTest

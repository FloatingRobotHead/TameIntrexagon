module
public import Arrangement
public import PlaneCover
public import ExteriorCells

/-!
# A finite plane arrangement for the box exterior

Add the six coordinate planes defining the closed box. Passage to a
subface preserves membership of the closed box and also preserves its
boundary. The corresponding statements for the tube use the affine
planes through the pieces of its rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Metric
noncomputable section

namespace BoxPlanes

def xFace (r : ℝ) : PlaneTest := ⟨Ambient.p₁,by
  intro h
  have e : (1:ℝ) = 0 := congrArg (fun f : R3 →ₗ[ℝ] ℝ => f (1,0,0)) h
  exact one_ne_zero e,r⟩

def yFace (r : ℝ) : PlaneTest := ⟨Ambient.p₂,by
  intro h
  have e : (1:ℝ) = 0 := congrArg (fun f : R3 →ₗ[ℝ] ℝ => f (0,1,0)) h
  exact one_ne_zero e,r⟩

def zFace (r : ℝ) : PlaneTest := ⟨Ambient.p₃,by
  intro h
  have e : (1:ℝ) = 0 := congrArg (fun f : R3 →ₗ[ℝ] ℝ => f (0,0,1)) h
  exact one_ne_zero e,r⟩

def faces (r : ℝ) : Set PlaneTest :=
  {xFace r,xFace (-r),yFace r,yFace (-r),zFace r,zFace (-r)}

theorem finite (r : ℝ) : (faces r).Finite := by simp [faces]

theorem interval {a b r : ℝ}
    (rp : 0 ≤ a-r → 0 ≤ b-r) (rn : a-r ≤ 0 → b-r ≤ 0)
    (lp : 0 ≤ a-(-r) → 0 ≤ b-(-r)) (ln : a-(-r) ≤ 0 → b-(-r) ≤ 0) :
    (|a| ≤ r → |b| ≤ r) ∧ (|b| < r → |a| < r) := by
  simp only [abs_le,abs_lt,sub_nonneg,sub_nonpos] at *
  exact ⟨fun h => ⟨lp h.1,rn h.2⟩,
    fun h => ⟨lt_of_not_ge (fun bad => h.1.not_ge (ln bad)),
      lt_of_not_ge (fun bad => h.2.not_ge (rp bad))⟩⟩

theorem transfer {x y : R3} {r : ℝ}
    (pos : ∀ p ∈ faces r, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ faces r, p.eval x ≤ 0 → p.eval y ≤ 0) :
    (x ∈ closedBall (0:R3) r → y ∈ closedBall (0:R3) r) ∧
    (y ∈ ball (0:R3) r → x ∈ ball (0:R3) r) := by
  have a := interval (a := x.1) (b := y.1) (r := r)
    (pos (xFace r) (by simp [faces])) (neg (xFace r) (by simp [faces]))
    (pos (xFace (-r)) (by simp [faces])) (neg (xFace (-r)) (by simp [faces]))
  have b := interval (a := x.2.1) (b := y.2.1) (r := r)
    (pos (yFace r) (by simp [faces])) (neg (yFace r) (by simp [faces]))
    (pos (yFace (-r)) (by simp [faces])) (neg (yFace (-r)) (by simp [faces]))
  have c := interval (a := x.2.2) (b := y.2.2) (r := r)
    (pos (zFace r) (by simp [faces])) (neg (zFace r) (by simp [faces]))
    (pos (zFace (-r)) (by simp [faces])) (neg (zFace (-r)) (by simp [faces]))
  simp only [mem_closedBall,mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
    max_le_iff,max_lt_iff]
  exact ⟨fun h => ⟨a.1 h.1,b.1 h.2.1,c.1 h.2.2⟩,fun h => ⟨a.2 h.1,b.2 h.2.1,c.2 h.2.2⟩⟩

end BoxPlanes
open BoxPlanes

variable {F : Domain → R3}

/-- Extra planes are allowed so the arrangement can respect marked
subsets, for instance the edges of the prescribed slope. -/
theorem exterior_arrangement_extra (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F) (R : ℝ)
    {extra : Set PlaneTest} (he : extra.Finite) :
    ∃ (J : Type) (_ : Fintype J) (A : Arrangement J), A.region = exterior F R ∧
      extra ⊆ range A.test ∧
      ∀ x ∈ A.region, x ∉ inside F R → ∀ y, A.label x ⊆ A.label y → y ∉ inside F R := by
  obtain ⟨S,hs,cover⟩ := boundary_planes pl
  let B := S ∪ faces R ∪ extra
  letI : Fintype ↥B := ((hs.union (finite R)).union he).fintype
  let u (p : PlaneTest) (h : p ∈ S) : B := ⟨p,Or.inl (Or.inl h)⟩
  let v (p : PlaneTest) (h : p ∈ faces R) : B := ⟨p,Or.inl (Or.inr h)⟩
  let A : Arrangement ↥B := {
    test := Subtype.val
    region := exterior F R
    compact := (isCompact_closedBall _ _).diff (unit_open F cf hi ho)
    saturated := by
      intro x hx y pos neg
      have box := transfer (x := x) (y := y) (r := R)
        (fun p m => pos (v p m)) (fun p m => neg (v p m))
      exact exterior_cells cf hi ho hs cover hx (box.1 hx.1)
        (fun p m => pos (u p m)) (fun p m => neg (u p m)) }
  refine ⟨↥B,inferInstance,A,rfl,fun p hp => ⟨⟨p,Or.inr hp⟩,rfl⟩,?_⟩
  intro x _ hx y labels hy
  obtain ⟨pos,neg⟩ := A.sub_iff.mp labels
  have box := transfer (x := x) (y := y) (r := R)
    (fun p m => pos (v p m)) (fun p m => neg (v p m))
  exact hx ⟨box.2 hy.1,fun h => hy.2 (tube_cells cf hi ho hs cover h
    (fun p m => pos (u p m)) (fun p m => neg (u p m)))⟩

/-- The closed exterior is a union of closed faces in a finite affine
plane arrangement, as is its boundary. -/
theorem exterior_arrangement (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F) (R : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (A : Arrangement J), A.region = exterior F R ∧
      ∀ x ∈ A.region, x ∉ inside F R → ∀ y, A.label x ⊆ A.label y → y ∉ inside F R := by
  obtain ⟨J,hJ,A,e,_,m⟩ := exterior_arrangement_extra cf hi ho pl R (finite_empty)
  exact ⟨J,hJ,A,e,m⟩

end
end WeakSakuma
end

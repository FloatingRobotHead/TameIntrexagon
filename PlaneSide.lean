module

public import Tame.LineFamily
public import Tame.SupportPlanes
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Supporting directions in a plane

Use one transverse vector per plane. With a point X fixed, two contacts
Y and Z supporting the same arc on the same oriented side of XY and XZ
give opposite determinant inequalities. Equality forces collinearity.
-/
namespace Tame.Ray.Box.Rear
open Set Topology Filter Function
noncomputable section

/-- A local planar contact admitting a supporting line through X.
The supporting functional must be nonconstant on the plane. -/
def WeakPlaneSide (K : Knot) (P : Set Space) (X : Space) (t : ℝ) : Prop :=
  ∃ F : Space →ₗ[ℝ] ℝ, F (K.curve t - X) = 0 ∧ (∃ C ∈ P, F (C-X) ≠ 0) ∧
    ∀ᶠ s in 𝓝 t, K.curve s ∈ P ∧ 0 ≤ F (K.curve s - X)

structure OrientedPlane (P : Set Space) where
  H : Space →L[ℝ] ℝ
  d : ℝ
  n : Space
  plane : P = {x | H x = d}
  unit : H n = 1

namespace OrientedPlane
variable {P : Set Space} (A : OrientedPlane P)

theorem listed {K : Knot} (h : P ∈ Support.planes K) : Nonempty (OrientedPlane P) := by
  obtain ⟨H,d,_,n,e,hn,_⟩ := h
  exact ⟨H,d,n,e,hn⟩

include A in
theorem closed : IsClosed P := by
  rw [A.plane]
  exact isClosed_eq A.H.continuous continuous_const

theorem diff {X Y : Space} (hx : X ∈ P) (hy : Y ∈ P) : A.H (Y-X) = 0 := by
  rw [A.plane] at hx hy
  rw [map_sub,show A.H X = A.d from hx,show A.H Y = A.d from hy,sub_self]

def B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private theorem update_2 (n x y : Space) :
    update ![n,x,(0:Space)] 2 y = ![n,x,y] := by
  funext i
  fin_cases i <;> simp [update]

/-- The oriented area form with first argument fixed. -/
def area (x : Space) : Space →ₗ[ℝ] ℝ where
  toFun y := B.det ![A.n,x,y]
  map_add' y z := by
    simpa only [update_2] using B.det.map_update_add ![A.n,x,(0:Space)] 2 y z
  map_smul' c y := by
    simpa only [update_2,smul_eq_mul, RingHom.id_apply] using B.det.map_update_smul ![A.n,x,(0:Space)] 2 c y

theorem swap (x y : Space) : A.area x y = - A.area y x := by
  have he : ![A.n,x,y] = ![A.n,y,x] ∘ Equiv.swap (1:Fin 3) 2 := by
    funext i
    fin_cases i <;> rfl
  change B.det ![A.n,x,y] = - B.det ![A.n,y,x]
  rw [he,B.det.map_swap _ (by decide : (1:Fin 3) ≠ 2)]

private def bilinear : Space →ₗ[ℝ] (Space →L[ℝ] ℝ) where
  toFun x := ⟨A.area x, (A.area x).continuous_of_finiteDimensional⟩
  map_add' x y := by
    ext z
    change A.area (x+y) z = A.area x z + A.area y z
    rw [A.swap,map_add,neg_add,← A.swap,← A.swap]
  map_smul' c x := by
    ext z
    change A.area (c • x) z = c * A.area x z
    rw [A.swap,map_smul,smul_eq_mul,← mul_neg,← A.swap]

theorem continuous_area {X : Type*} [TopologicalSpace X] {u v : X → Space}
    (cu : Continuous u) (cv : Continuous v) : Continuous fun x => A.area (u x) (v x) :=
  (A.bilinear.continuous_of_finiteDimensional.comp cu).clm_apply cv

theorem area_zero {x y : Space} (hx : A.H x = 0) (hy : A.H y = 0) (non : x ≠ 0)
    (e : A.area x y = 0) : y ∈ Submodule.span ℝ {x} := by
  by_contra off
  have hi : LinearIndependent ℝ ![y,x] :=
    linearIndependent_fin2.mpr ⟨non, fun c h => off (Submodule.mem_span_singleton.mpr ⟨c,h⟩)⟩
  have avoid : A.n ∉ Submodule.span ℝ {y,x} := by
    have sub : Submodule.span ℝ {y,x} ≤ A.H.ker := by
      apply Submodule.span_le.mpr
      rintro z (rfl | hz)
      · exact hy
      obtain rfl : z = x := hz
      exact hx
    intro h
    exact one_ne_zero (A.unit.symm.trans (sub h))
  have hi' : LinearIndependent ℝ ![A.n,y,x] :=
    hi.finCons (by rw [Matrix.range_cons_cons_empty]; exact avoid)
  have ht := hi'.span_eq_top_of_card_eq_finrank (by simp)
  have nz : A.area y x ≠ 0 := isUnit_iff_ne_zero.mp (B.is_basis_iff_det.mp ⟨hi',ht⟩)
  rw [A.swap] at e
  exact nz (neg_eq_zero.mp e)

/-- The sign may be selected once for the whole local arc. -/
theorem oriented {K : Knot} {X : Space} {t : ℝ} (hx : X ∈ P) (ne : X ≠ K.curve t)
    (h : WeakPlaneSide K P X t) :
    ∃ b : Bool, ∀ᶠ s in 𝓝 t, K.curve s ∈ P ∧
      0 ≤ (if b then A.area (K.curve t-X) (K.curve s-X) else -A.area (K.curve t-X) (K.curve s-X)) := by
  obtain ⟨F,ft,⟨C,hC,nc⟩,near⟩ := h
  let Y := K.curve t - X
  let V := C - X
  have fy : F Y = 0 := ft
  have nv : F V ≠ 0 := nc
  have ny : Y ≠ 0 := sub_ne_zero.mpr ne.symm
  have hy : A.H Y = 0 := A.diff hx near.self_of_nhds.1
  have hv : A.H V = 0 := A.diff hx hC
  have vanish (Z : Space) (hz : A.H Z = 0) (az : A.area Y Z = 0) : F Z = 0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (A.area_zero hy hz ny az)
    rw [map_smul,fy,smul_zero]
  have non : A.area Y V ≠ 0 := fun e => nv (vanish _ hv e)
  let r := A.area Y V / F V
  have eq (Z : Space) (hz : A.H Z = 0) : A.area Y Z = F Z * r := by
    have z := vanish (A.area Y V • Z - A.area Y Z • V)
      (by rw [map_sub,map_smul,map_smul,hz,hv,smul_zero,smul_zero,sub_self])
      (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at z
    unfold r
    rw [← mul_div_assoc,eq_div_iff nv,mul_comm (F Z)]
    exact z.symm
  rcases (show r ≠ 0 from div_ne_zero non nv).lt_or_gt with neg|pos
  · refine ⟨false,near.mono fun s hs => ⟨hs.1,?_⟩⟩
    change 0 ≤ -A.area Y (K.curve s - X)
    rw [eq _ (A.diff hx hs.1)]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hs.2 neg.le)
  refine ⟨true,near.mono fun s hs => ⟨hs.1,?_⟩⟩
  change 0 ≤ A.area Y (K.curve s - X)
  rw [eq _ (A.diff hx hs.1)]
  exact mul_nonneg hs.2 pos.le

end OrientedPlane
end
end Tame.Ray.Box.Rear

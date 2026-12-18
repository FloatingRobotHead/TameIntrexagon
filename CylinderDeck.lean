module

public import CylinderLift
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The action of a lift on horizontal translations

Uniqueness of lifts makes each increment constant. The reverse implication
on fibers puts both standard basis vectors in the image of the induced
linear map, so the map is invertible.
-/
namespace Tame.Cylinder
noncomputable section

private def shift (z : ℤ × ℤ) : X := ((z.1, z.2), 0)

private theorem cover_zero_iff (x : X) : cover x = 0 ↔ ∃ z, x = shift z := by
  rw [Prod.ext_iff, Prod.ext_iff]
  change (((x.1.1 : AddCircle (1:ℝ)) = 0 ∧ (x.1.2 : AddCircle (1:ℝ)) = 0) ∧
    x.2 = 0) ↔ _
  simp only [AddCircle.coe_eq_zero_iff, zsmul_one]
  constructor
  · rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,ht⟩
    exact ⟨(a,b), Prod.ext (Prod.ext ha.symm hb.symm) ht⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,rfl⟩

private theorem cover_shift (x : X) (z : ℤ × ℤ) : cover (x + shift z) = cover x := by
  change cover x + cover (shift z) = cover x
  rw [(cover_zero_iff _).mpr ⟨z,rfl⟩, add_zero]

variable {G : X ≃ₜ X} (hc : ∀ x y, cover (G x) = cover (G y) ↔ cover x = cover y)

include hc in
private theorem increment (x : X) (z : ℤ × ℤ) :
    G (x + shift z) - G x = G (shift z) - G 0 := by
  let f (y : X) := G (y + shift z) - G y
  have cf : Continuous f :=
    (G.continuous.comp (continuous_id.add continuous_const)).sub G.continuous
  have e (y : X) : cover (f y) = 0 := by
    change cover (G (y + shift z)) - cover (G y) = 0
    exact sub_eq_zero.mpr ((hc _ _).mpr (cover_shift y z))
  have same : f = fun _ => f 0 :=
    lift_unique cf continuous_const (fun y => (e y).trans (e 0).symm) 0 rfl
  simpa only [f,zero_add] using congrFun same x

private def action : (ℤ × ℤ) →+ (ℝ × ℝ) where
  toFun z := (G (shift z) - G 0).1
  map_zero' := by
    have e : shift 0 = 0 := by simp [shift]
    rw [e,sub_self,Prod.fst_zero]
  map_add' := by
    intro z w
    have e : shift (z+w) = shift z + shift w := by simp [shift,Prod.mk_add_mk]
    rw [e,←increment hc (shift z) w,←Prod.fst_add]
    congr 1
    rw [add_comm (G (shift z) - G 0),sub_add_sub_cancel]

private def planar : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (action hc (1,0)) +
  (LinearMap.snd ℝ ℝ ℝ).smulRight (action hc (0,1))

private theorem planar_integer (z : ℤ × ℤ) :
    planar hc (shift z).1 = (G (shift z) - G 0).1 := by
  change (z.1:ℝ) • action hc (1,0) + (z.2:ℝ) • action hc (0,1) = action hc z
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ←map_zsmul, ←map_zsmul, ←map_add]
  simp [Prod.smul_mk,Prod.mk_add_mk]

private theorem planar_surj : Function.Surjective (planar hc) := by
  have pre (z : ℤ × ℤ) : ∃ v, planar hc v = (shift z).1 := by
    obtain ⟨y,hy⟩ := G.surjective (G 0 + shift z)
    have h : cover y = 0 := (hc y 0).mp (by rw [hy,cover_shift])
    obtain ⟨w,rfl⟩ := (cover_zero_iff y).mp h
    exact ⟨(shift w).1, by rw [planar_integer,hy,add_sub_cancel_left]⟩
  obtain ⟨u,hu⟩ := pre (1,0)
  obtain ⟨v,hv⟩ := pre (0,1)
  rintro ⟨a,b⟩
  exact ⟨a • u + b • v, by simp [map_add,map_smul,hu,hv,shift,Prod.smul_mk,Prod.mk_add_mk]⟩

/-- The two horizontal deck translations determine an invertible real linear map. -/
theorem deck (G : X ≃ₜ X) (hc : ∀ x y, cover (G x) = cover (G y) ↔ cover x = cover y) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ (x : X) (a b : ℤ),
      G (x + (((a:ℝ),(b:ℝ)),(0:ℝ))) = G x + (A ((a:ℝ),(b:ℝ)),0) := by
  let A := LinearEquiv.ofBijective (planar hc)
    ⟨LinearMap.injective_iff_surjective.mpr (planar_surj hc), planar_surj hc⟩
  refine ⟨A.toContinuousLinearEquiv,fun x a b => ?_⟩
  let z := (a,b)
  change G (x + shift z) = G x + (planar hc (shift z).1,0)
  rw [←sub_eq_iff_eq_add',increment hc,planar_integer]
  refine Prod.ext rfl ?_
  change (G (shift z)).2 - (G 0).2 = 0
  exact sub_eq_zero.mpr (congrArg (fun y : Y => y.2) ((hc _ _).mpr
    ((cover_zero_iff _).mpr ⟨z,rfl⟩)))

end
end Tame.Cylinder

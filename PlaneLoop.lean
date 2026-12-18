module

public import PairLoop
public import CommonLoop

@[expose] public section

/-!
# Projected and planar unknots in arbitrary coordinates

The missing direction of the chords need not be a coordinate axis.
In particular, a continuous simple closed curve in any affine plane
is ambiently isotopic in three-space to the round circle.
-/
namespace Tame
open Set
noncomputable section

namespace PairArc

private def axis : Space := !₂[(1:ℝ),0,0]

private theorem auxiliary {v : Space} (hv : v ≠ 0) :
    ∃ L : Space →ₗ[ℝ] ℝ, L axis = 1 ∧ L v ≠ 0 := by
  by_cases h : v 0 = 0
  · have alt : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra! bad
      apply hv
      ext i
      fin_cases i
      · exact h
      · exact bad.1
      exact bad.2
    rcases alt with a|a
    · refine ⟨EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1,?_,?_⟩
      · exact add_zero (1:ℝ)
      change v 0 + v 1 ≠ 0
      rwa [h,zero_add]
    refine ⟨EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 2,?_,?_⟩
    · exact add_zero (1:ℝ)
    change v 0 + v 2 ≠ 0
    rwa [h,zero_add]
  exact ⟨EuclideanSpace.projₗ 0,rfl,h⟩

private theorem align {v : Space} (hv : v ≠ 0) :
    ∃ (A : Space ≃L[ℝ] Space) (c : ℝ), A axis = c • v := by
  obtain ⟨L,la,lv⟩ := auxiliary hv
  let c := (L v)⁻¹
  let w := c • v - axis
  have lw : L w = 0 := by
    unfold w c
    rw [map_sub,map_smul,la,smul_eq_mul,inv_mul_cancel₀ lv,sub_self]
  let A : Space ≃ₗ[ℝ] Space :=
    { (LinearMap.id + L.smulRight w : Space →ₗ[ℝ] Space) with
      invFun := fun y => y - L y • w
      left_inv := by
        intro x
        change x + L x • w - L (x + L x • w) • w = x
        rw [map_add,map_smul,lw,smul_zero,add_zero,add_sub_cancel_right]
      right_inv := by
        intro x
        change x - L x • w + L (x - L x • w) • w = x
        rw [map_sub,map_smul,lw,smul_zero,sub_zero,sub_add_cancel] }
  refine ⟨A.toContinuousLinearEquiv,c,?_⟩
  change axis + L axis • w = c • v
  rw [la,one_smul]
  exact add_sub_cancel _ _

private theorem on_axis {x y : Space}
    (same : (⟨x 1,x 2⟩ : ℂ) = ⟨y 1,y 2⟩) :
    x-y = (x 0-y 0) • axis := by
  have e : x 1 = y 1 := congrArg Complex.re same
  have d : x 2 = y 2 := congrArg Complex.im same
  ext i
  fin_cases i
  · exact (mul_one (x 0-y 0)).symm
  · change x 1 - y 1 = (x 0-y 0) * 0
    rw [e,sub_self,mul_zero]
  change x 2 - y 2 = (x 0-y 0) * 0
  rw [d,sub_self,mul_zero]

theorem projected_in_direction (u : ℝ → Space) (cu : Continuous u) (per : Function.Periodic u 1)
    (emb : InjOn u (Ico (0:ℝ) 1)) {v : Space} (hv : v ≠ 0)
    (inj : ∀ x ∈ range u, ∀ y ∈ range u, ∀ r : ℝ, x - y = r • v → x = y) :
    IsUnknot (range u) := by
  obtain ⟨A,c,eq⟩ := align hv
  apply (PreservesRound.linear A.symm).pullback
  rw [← range_comp]
  apply projected_loop _ (A.symm.continuous.comp cu) (fun t => congrArg A.symm (per t))
  intro s hs t ht same
  apply emb hs ht
  let r := (A.symm (u s)) 0 - (A.symm (u t)) 0
  apply inj _ (mem_range_self _) _ (mem_range_self _) (r*c)
  have e : A.symm (u s) - A.symm (u t) = r • axis := on_axis same
  have d := congrArg A e
  rw [map_sub,A.apply_symm_apply,A.apply_symm_apply,map_smul,eq,smul_smul] at d
  exact d

end PairArc

theorem unknot_of_line_injective (K : Knot) {v : Space} (hv : v ≠ 0)
    (inj : ∀ x ∈ range K.curve, ∀ y ∈ range K.curve, ∀ r : ℝ, x - y = r • v → x = y) :
    IsUnknot (range K.curve) :=
  PairArc.projected_in_direction K.curve K.continuous K.periodic K.embedded hv inj

theorem unknot_of_planar (K : Knot) {P : Set Space}
    (hp : Ray.Box.IsPlane P) (sub : range K.curve ⊆ P) : IsUnknot (range K.curve) := by
  obtain ⟨H,d,hn,rfl⟩ := hp
  obtain ⟨v,hv⟩ := surjective_of_nonzero_of_finrank_eq_one (K := ℝ) (by simp) hn 1
  have nz : v ≠ 0 := fun e => zero_ne_one ((map_zero H).symm.trans (e ▸ hv))
  apply unknot_of_line_injective K nz
  intro x hx y hy r e
  have q := congrArg H e
  rw [map_sub,map_smul,show H x = d from sub hx,show H y = d from sub hy,
    sub_self,hv,smul_eq_mul,mul_one] at q
  rw [← q,zero_smul] at e
  exact sub_eq_zero.mp e

end
end Tame

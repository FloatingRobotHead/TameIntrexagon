module

public import PlaneFactor
public import PlanePush

@[expose] public section

/-!
# Lifting a circle coordinate on a nonseparating plane compactum

Move the finite zero set outside a closed ball containing the compactum
while fixing the compactum. The argument then lifts on the entire ball.
-/
namespace Tame
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

theorem plane_lift_of_nonseparating {K : Set P} (cp : IsCompact K) (conn : ∀ a ∉ K, ∀ b ∉ K, JoinedIn Kᶜ a b)
    (f : C(↥K,𝕋)) : ∃ g : C(↥K,ℝ), ∀ x : K, (g x : 𝕋) = f x := by
  obtain ⟨F,cF,fin,nz,g,eq⟩ := plane_factor cp f
  have dis : Disjoint {x | F x = 0} K :=
    Set.disjoint_left.mpr (fun x e hx => nz ⟨x,hx⟩ e)
  obtain ⟨R,bound⟩ := cp.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : P → P) K)
  let B := Metric.closedBall (0:P) (max 0 R)
  obtain ⟨h,fix,avoid⟩ := plane_push cp conn fin dis (max 0 R)
  let i (x : K) : B := ⟨x.val,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (bound _ x.property).trans (le_max_right _ _)⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  letI : ContractibleSpace B := (convex_closedBall (0:P) (max 0 R)).contractibleSpace
    ⟨0,Metric.mem_closedBall_self (le_max_left _ _)⟩
  let a (x : B) := arg (F (h.symm x.val))
  have ca : Continuous a := by
    apply arg_cont (cF.comp (h.symm.continuous.comp continuous_subtype_val))
    intro x e
    exact avoid _ e ((h.apply_symm_apply x.val).symm ▸ x.property)
  obtain ⟨b,cb,be⟩ := real_lift a ca
  refine ⟨⟨fun x => g x + b (i x),g.continuous.add (cb.comp ci)⟩,?_⟩
  intro x
  have back : h.symm (i x).val = x.val :=
    h.symm_apply_eq.mpr (fix x.property).symm
  have e : (b (i x) : 𝕋) = arg (F (h.symm (i x).val)) := be (i x)
  change ((g x + b (i x) : ℝ) : 𝕋) = f x
  rw [AddCircle.coe_add,e,back,eq x]

end
end Tame

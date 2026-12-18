module

public import PhaseEdges
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-! A compact plane separator cuts one of the marked points off from
a large circle centered at that point. The angle map then winds once. -/
namespace Tame.PlaneObserver
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => ℝ × ℝ
local notation "𝕋" => AddCircle (1 : ℝ)

def j : P ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph

def angle (c x : P) : 𝕋 := arg (j x - j c)

theorem angle_cont (c : P) {S : Set P} (h : c ∉ S) : ContinuousOn (angle c) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine arg_cont ((j.continuous.comp continuous_subtype_val).sub continuous_const) ?_
  intro x hx
  exact h ((j.injective (sub_eq_zero.mp hx)) ▸ x.property)

def Exterior (K : Set P) (c : P) : Prop :=
  ∃ u : 𝕋 → P, Continuous u ∧ ∀ t, angle c (u t) = t ∧ ¬JoinedIn Kᶜ c (u t)

private theorem far {K : Set P} (hc : IsCompact K) :
    ∃ q : P, ∀ c ∈ K,
      0 < ‖j q - j c‖ ∧ ∀ x ∈ K, ‖j x - j c‖ < ‖j q - j c‖ := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn j.continuous.continuousOn
  obtain ⟨z,hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (isCompact_closedBall (0 : ℂ) (3*A)).ne_univ
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hz
  refine ⟨j.symm z,fun c hc => ?_⟩
  rw [j.apply_symm_apply]
  have lo := norm_sub_norm_le z (j c)
  constructor
  · linarith [hA c hc,norm_nonneg (j c)]
  intro x hx
  linarith [hA c hc,hA x hx,norm_sub_le (j x) (j c)]

private theorem outer {K : Set P} {q c : P} (cut : ¬JoinedIn Kᶜ c q)
    (hp : 0 < ‖j q - j c‖) (bound : ∀ x ∈ K, ‖j x - j c‖ < ‖j q - j c‖) :
    Exterior K c := by
  let r := ‖j q - j c‖
  let u (t : 𝕋) := j.symm (j c + r • (angleMap t : ℂ))
  have cu : Continuous u := by unfold u; fun_prop
  have delta (t : 𝕋) : j (u t) - j c = r • (angleMap t : ℂ) := by
    rw [show u t = _ from rfl,j.apply_symm_apply,add_sub_cancel_left]
  have radial (t : 𝕋) : ‖j (u t) - j c‖ = r := by
    rw [delta,norm_smul_of_nonneg hp.le,Circle.norm_coe,mul_one]
  have avoid (t : 𝕋) : u t ∉ K := fun h => (bound _ h).ne (radial t)
  have nq := norm_pos_iff.mp hp
  have back : u (angle c q) = q := by
    unfold u angle arg
    rw [dif_pos nq,angleMap.apply_symm_apply]
    change j.symm (j c + r • (r⁻¹ • (j q - j c))) = q
    rw [smul_inv_smul₀ hp.ne',add_sub_cancel,j.symm_apply_apply]
  refine ⟨u,cu,fun t => ⟨?_,?_⟩⟩
  · have nt : j (u t) - j c ≠ 0 := norm_pos_iff.mp (hp.trans_eq (radial t).symm)
    unfold angle arg
    rw [dif_pos nt,Homeomorph.symm_apply_eq]
    apply Circle.ext
    change ‖j (u t) - j c‖⁻¹ • (j (u t) - j c) = (angleMap t : ℂ)
    rw [radial,delta,inv_smul_smul₀ hp.ne']
  intro p
  apply cut
  have path := (joinedIn_univ.mpr (PathConnectedSpace.joined t (angle c q))).map cu.continuousOn
  rw [back] at path
  refine p.trans (path.mono ?_)
  rintro _ ⟨v,_,rfl⟩
  exact avoid v

theorem outer_circles {K S : Set P} (hc : IsCompact K) (hs : IsCompact S) :
    ∃ q : P, ∀ c ∈ S, ¬JoinedIn Kᶜ c q → Exterior K c := by
  obtain ⟨q,hq⟩ := far (hc.union hs)
  refine ⟨q,fun c h cut => ?_⟩
  obtain ⟨p,b⟩ := hq c (Or.inr h)
  exact outer cut p fun x hx => b x (Or.inl hx)

end
end Tame.PlaneObserver

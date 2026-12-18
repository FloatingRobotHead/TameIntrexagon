module

public import PlaneBasisReduction

@[expose] public section

/-! Radial bounds on the bounded side of a planar separator. -/
namespace Tame
open Set Metric
local notation "P" => (ℝ × ℝ)

theorem side_bounds {K : Set P} (_h0 : (0:P) ∉ K)
    (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0)) {r R : ℝ} (hr : 0 < r) (lt : r < R)
    (small : ∀ x ∈ K, r < ‖x‖) (large : ∀ x ∈ K, ‖x‖ < R) :
    (∀ x ∉ pathComponentIn Kᶜ 0, r < ‖x‖) ∧ (∀ x ∈ pathComponentIn Kᶜ 0, ‖x‖ < R) := by
  constructor
  · intro x hx
    by_contra! le
    apply hx
    have mem : (0:P) ∈ closedBall 0 r := mem_closedBall_self hr.le
    have endpt : x ∈ closedBall 0 r := by rwa [mem_closedBall,dist_zero_right]
    apply (((convex_closedBall (0:P) r).isPathConnected ⟨0,mem⟩).joinedIn _ mem _ endpt).mono
    intro y hy h
    rw [mem_closedBall,dist_zero_right] at hy
    exact (small _ h).not_ge hy
  intro x hx
  by_contra! ge
  obtain ⟨B,hB⟩ := bd.exists_norm_le
  have nx : 0 < ‖x‖ := (hr.trans lt).trans_le ge
  let t := 1 + (|B|+1) / ‖x‖
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have p : JoinedIn (Ici (1:ℝ)) 1 t :=
    ((convex_Ici (1:ℝ)).isPathConnected ⟨1,mem_Ici.mpr le_rfl⟩).joinedIn _ (mem_Ici.mpr le_rfl) _ ht
  have q := p.map (f := fun s : ℝ => s • x) (continuous_id.smul continuous_const).continuousOn
  simp only [one_smul] at q
  have ray : JoinedIn Kᶜ x (t • x) := by
    apply q.mono
    rintro _ ⟨s,hs,rfl⟩ h
    have s1 : 1 ≤ s := hs
    have hl := large _ h
    rw [norm_smul_of_nonneg (zero_le_one.trans s1)] at hl
    exact hl.not_ge (ge.trans (le_mul_of_one_le_left nx.le s1))
  have bad := hB _ (JoinedIn.trans hx ray)
  rw [norm_smul_of_nonneg (zero_le_one.trans ht),show t = 1 + (|B|+1) / ‖x‖ from rfl,add_mul,
    div_mul_cancel₀ _ nx.ne'] at bad
  linarith [le_abs_self B]

theorem two_sides_map {K : Set P} (two : TwoSides K) (F : P ≃ₜ P) : TwoSides (F '' K) := by
  obtain ⟨a,b,ha,hb,sep,conn⟩ := two
  have eq : F '' Kᶜ = (F '' K)ᶜ := by
    rw [F.image_eq_preimage_symm,F.image_eq_preimage_symm,preimage_compl]
  refine ⟨F a,F b,fun h => ha (F.injective.mem_set_image.mp h),
    fun h => hb (F.injective.mem_set_image.mp h),?_,?_⟩
  · rw [←eq]
    exact fun h => sep ((F.isEmbedding.isInducing.joinedIn_image ha hb).mp h)
  intro z hz
  obtain ⟨y,rfl⟩ := F.surjective z
  rw [←eq]
  exact (conn y (fun h => hz (mem_image_of_mem _ h))).imp
    (fun p => p.map F.continuous.continuousOn) (fun p => p.map F.continuous.continuousOn)

end Tame

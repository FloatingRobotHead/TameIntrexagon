module

public import PlaneRadius
public import PlaneCellTree

@[expose] public section

/-!
# Matching a round inner boundary during compression

The compression is a homothety near the origin. First resize the
specified disk into this neighborhood. The composite then sends the
disk exactly onto a smaller disk, while still moving the prescribed
compact set into the original open disk.
-/
namespace Tame
open Set Metric Filter Topology
local notation "P" => (ℝ × ℝ)

private theorem scaled_ball (G : P ≃ₜ P) {t s : ℝ} (ht : 0 < t)
    (sc : ∀ x ∈ closedBall (0:P) s, G x = t • x) :
    G '' closedBall 0 s = closedBall 0 (t*s) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [sc x hx,mem_closedBall,dist_zero_right,norm_smul_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall] using hx) ht.le
  intro y hy
  have h : t⁻¹ • y ∈ closedBall (0:P) s := by
    rw [mem_closedBall,dist_zero_right,norm_smul_of_nonneg (inv_pos.mpr ht).le,inv_mul_le_iff₀ ht]
    simpa [mem_closedBall] using hy
  exact ⟨_,h,(sc _ h).trans (smul_inv_smul₀ ht.ne' _)⟩

theorem adjust_inner_disk {U V : Set P} {r R : ℝ} (hr : 0 < r) (rR : r < R)
    (disk : closedBall 0 R ⊆ U) (G : P ≃ₜ P) (fix : EqOn G id Uᶜ)
    (send : MapsTo G ((closure U \ V) ∪ closedBall 0 R) (ball 0 r))
    (zero : G 0 = 0) {t : ℝ} (ht : 0 < t) (sc : ∀ᶠ x in 𝓝 (0:P), G x = t • x) :
    ∃ (h : P ≃ₜ P) (a : ℝ), 0 < a ∧ a < r ∧ h 0 = 0 ∧ EqOn h id Uᶜ ∧
      (∀ x, a ≤ ‖h x‖ ↔ r ≤ ‖x‖) ∧ ∀ x ∈ U, x ∉ V → ‖h x‖ < r := by
  obtain ⟨δ,pos,agree⟩ := nhds_basis_closedBall.mem_iff.mp sc
  obtain ⟨s,hs,lim⟩ := exists_between (lt_min (hr.trans rR) (lt_min pos (div_pos hr ht)))
  obtain ⟨sR,sd,sr⟩ := lt_min_iff.mp lim |>.imp_right lt_min_iff.mp
  obtain ⟨f,hf,im,zf⟩ := Cylinder.resize_ball_zero hr hs rR sR
  let h := f.trans G
  have exact_disk : h '' closedBall 0 r = closedBall 0 (t*s) := by
    change (G ∘ f) '' _ = _
    rw [image_comp,im]
    exact scaled_ball G ht (fun _ hx => agree (closedBall_subset_closedBall sd.le hx))
  have outside (x : P) (hx : x ∉ U) : f x = x := by
    apply hf
    exact le_of_not_gt fun k => hx (disk (by simpa [mem_closedBall] using k.le))
  refine ⟨h,t*s,mul_pos ht hs,by rw [mul_comm]; exact (lt_div_iff₀ ht).mp sr,
    by rw [Homeomorph.trans_apply,zf,zero],?_,?_,?_⟩
  · intro x hx
    exact (congrArg G (outside x hx)).trans (fix hx)
  · intro x
    have inside : h '' ball 0 r = ball 0 (t*s) := by
      rw [←interior_closedBall' (0:P) r,h.image_interior,exact_disk,interior_closedBall']
    have e := h.injective.mem_set_image (a := x) (s := ball (0:P) r)
    rw [inside,mem_ball,mem_ball,dist_zero_right,dist_zero_right] at e
    exact not_lt.symm.trans ((not_congr e).trans not_lt)
  intro x hx xv
  have mem : f x ∈ (closure U \ V) ∪ closedBall 0 R := by
    by_cases large : R ≤ ‖x‖
    · rw [hf x large]
      exact Or.inl ⟨subset_closure hx,xv⟩
    right
    rw [mem_closedBall,dist_zero_right]
    by_contra! gt
    have e : f x = x := f.injective (hf (f x) gt.le)
    exact large (e ▸ gt.le)
  exact (dist_zero_right (G (f x))).symm.trans_lt (send mem)

theorem larger_inner_disk {K : Set P} (cp : IsCompact K) (cn : IsConnected K)
    {r : ℝ} (hr : 0 < r) (small : ∀ x ∈ K, r < ‖x‖) :
    ∃ R : ℝ, r < R ∧ closedBall 0 R ⊆ pathComponentIn Kᶜ 0 := by
  obtain ⟨x,hx,m⟩ := cp.exists_isMinOn cn.nonempty continuous_id.norm.continuousOn
  obtain ⟨R,lo,hi⟩ := exists_between (small x hx)
  have mem : (0:P) ∈ closedBall 0 R := mem_closedBall_self (hr.trans lo).le
  refine ⟨R,lo,((convex_closedBall (0:P) R).isPathConnected ⟨_,mem⟩).subset_pathComponentIn mem ?_⟩
  intro y hy ky
  exact (hi.trans_le (m ky)).not_ge (by simpa [mem_closedBall] using hy)

end Tame

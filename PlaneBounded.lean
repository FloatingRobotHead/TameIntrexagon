module

public import PlaneBasisReduction

@[expose] public section

/-! A compact subset of the plane has only one unbounded complementary
domain. In the maximum norm, two axis-parallel segments take any point
outside a large square to a fixed outer corner. -/
namespace Tame
open Set
local notation "P" => ℝ × ℝ
variable {K : Set P} {a b : P}

theorem outer_join {R t : ℝ} (bound : ∀ z ∈ K, ‖z‖ ≤ R) (ht : R < ‖t‖)
    {x : P} (hx : R < ‖x‖) : JoinedIn Kᶜ x (t,t) := by
  have path (u v : ℝ) : JoinedIn univ u v :=
    joinedIn_univ.mpr (PathConnectedSpace.joined _ _)
  have vert (u v : ℝ) (h : R < ‖u‖) : JoinedIn Kᶜ (u,v) (u,t) := by
    refine ((path v t).map (continuous_const.prodMk continuous_id).continuousOn).mono ?_
    rintro _ ⟨y,_,rfl⟩ k
    exact h.not_ge ((norm_fst_le (u,y)).trans (bound _ k))
  have horiz (u v : ℝ) (h : R < ‖v‖) : JoinedIn Kᶜ (u,v) (t,v) := by
    refine ((path u t).map (continuous_id.prodMk continuous_const).continuousOn).mono ?_
    rintro _ ⟨y,_,rfl⟩ k
    exact h.not_ge ((norm_snd_le (y,v)).trans (bound _ k))
  rw [Prod.norm_def,lt_max_iff] at hx
  rcases hx with h|h
  · exact (vert _ _ h).trans (horiz _ _ ht)
  exact (horiz _ _ h).trans (vert _ _ ht)

theorem bounded_side_of_cut (cp : IsCompact K) (cut : ¬JoinedIn Kᶜ a b) :
    Bornology.IsBounded (pathComponentIn Kᶜ a) ∨ Bornology.IsBounded (pathComponentIn Kᶜ b) := by
  obtain ⟨R,h⟩ := cp.isBounded.exists_norm_le
  let t := |R|+1
  have big : R < ‖t‖ := by
    unfold t
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  have small (c : P) (no : ¬JoinedIn Kᶜ c (t,t)) :
      Bornology.IsBounded (pathComponentIn Kᶜ c) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R,fun x hx => ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun l => no (JoinedIn.trans hx (outer_join h big l))
  by_cases p : JoinedIn Kᶜ a (t,t)
  · exact Or.inr (small b fun q => cut (p.trans q.symm))
  exact Or.inl (small a p)

theorem bounded_side (cp : IsCompact K) (s : TwoSides K) :
    ∃ a : P, a ∉ K ∧ Bornology.IsBounded (pathComponentIn Kᶜ a) := by
  obtain ⟨a,b,ha,hb,cut,_⟩ := s
  exact (bounded_side_of_cut cp cut).elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)

theorem bounded_image (b : Bornology.IsBounded (pathComponentIn Kᶜ a)) (F : P ≃ₜ P) :
    Bornology.IsBounded (pathComponentIn (F '' K)ᶜ (F a)) := by
  refine (b.isCompact_closure.image F.continuous).isBounded.subset ?_
  intro x hx
  have p := JoinedIn.map hx F.symm.continuous.continuousOn
  rw [F.symm_apply_apply] at p
  refine ⟨F.symm x,subset_closure (show F.symm x ∈ pathComponentIn Kᶜ a from ?_),
    F.apply_symm_apply x⟩
  apply p.mono
  rintro _ ⟨y,hy,rfl⟩ h
  exact hy ⟨F.symm y,h,F.apply_symm_apply y⟩

end Tame

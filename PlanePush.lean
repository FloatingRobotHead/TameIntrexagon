module

public import PushOpen
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite sets can be moved off a disk or annulus while fixing a given
compact set, provided the target meets each complementary component. -/
namespace Tame
open Set Metric
local notation "E" => ℝ × ℝ

private theorem far_point (t : ℝ) : ∃ y : E, t < ‖y‖ := by
  refine ⟨(|t|+1,0),lt_of_lt_of_le ?_ (norm_fst_le _)⟩
  change t < ‖|t|+1‖
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self t]

theorem plane_push {K : Set E} (hc : IsCompact K)
    (conn : ∀ a ∉ K, ∀ b ∉ K, JoinedIn Kᶜ a b)
    {Z : Set E} (hz : Z.Finite) (dis : Disjoint Z K) (R : ℝ) :
    ∃ h : E ≃ₜ E, EqOn h id K ∧ ∀ z ∈ Z, h z ∉ closedBall 0 R := by
  obtain ⟨L,hL⟩ := hc.isBounded.exists_norm_le
  obtain ⟨y,hy⟩ := far_point (max L R)
  refine push_finite_to_open hc.isClosed isClosed_closedBall.isOpen_compl ?_ hz dis
  intro x hx
  refine ⟨y,?_,conn x hx y (fun h => (max_lt_iff.mp hy).1.not_ge (hL _ h))⟩
  simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using (max_lt_iff.mp hy).2

theorem plane_push_two {K : Set E} (hc : IsCompact K) {a b : E}
    (ha : a ∉ K) (hb : b ∉ K) (_sep : ¬JoinedIn Kᶜ a b)
    (conn : ∀ z ∉ K, JoinedIn Kᶜ a z ∨ JoinedIn Kᶜ b z)
    {Z : Set E} (hz : Z.Finite) (dis : Disjoint Z K) :
    ∃ (h : E ≃ₜ E) (c : E) (r R : ℝ), EqOn h id K ∧ 0 < r ∧ r < R ∧
      (∀ x ∈ K, r < dist x c ∧ dist x c < R) ∧
      ∀ z ∈ Z, dist (h z) c < r ∨ R < dist (h z) c := by
  obtain ⟨L,hL⟩ := hc.isBounded.exists_norm_le
  let B := max ‖a‖ ‖b‖
  let R := |L| + B + 2
  have nn : 0 ≤ B := (norm_nonneg a).trans (le_max_left _ _)
  have big : 1 < R := by unfold R; linarith [abs_nonneg L]
  obtain ⟨y,hy⟩ := far_point (R + B)
  have ny : y ∉ K := by
    intro h
    unfold R at hy
    linarith [hL _ h,le_abs_self L]
  have pick : ∃ c ∉ K, ‖c‖ ≤ B ∧ ∀ x ∉ K, JoinedIn Kᶜ x c ∨ JoinedIn Kᶜ x y := by
    rcases conn y ny with u|u
    · refine ⟨b,hb,le_max_right _ _,fun x hx => ?_⟩
      exact (conn x hx).elim (fun h => .inr (h.symm.trans u)) (fun h => .inl h.symm)
    refine ⟨a,ha,le_max_left _ _,fun x hx => ?_⟩
    exact (conn x hx).elim (fun h => .inl h.symm) (fun h => .inr (h.symm.trans u))
  obtain ⟨c,nc,bc,reach⟩ := pick
  obtain ⟨d,hd,cd⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds nc)
  let r := min (d/2) 1
  have pos : 0 < r := lt_min (by linarith) one_pos
  have inside : r < R := lt_of_le_of_lt (min_le_right _ _) big
  have outside : R < dist y c := by
    have h := dist_triangle y c 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith
  let U := {z : E | dist z c < r ∨ R < dist z c}
  have ou : IsOpen U :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).union
      (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have meets : ∀ x ∉ K, ∃ z ∈ U, JoinedIn Kᶜ x z := by
    intro x hx
    rcases reach x hx with p|p
    · exact ⟨c,Or.inl (by rwa [dist_self]),p⟩
    exact ⟨y,Or.inr outside,p⟩
  obtain ⟨h,fix,off⟩ := push_finite_to_open hc.isClosed ou meets hz dis
  refine ⟨h,c,r,R,fix,pos,inside,?_,off⟩
  intro x hx
  have ge : d ≤ dist x c := le_of_not_gt (fun lt => cd lt hx)
  have h := dist_triangle x 0 c
  rw [dist_zero_right,dist_zero_left] at h
  constructor
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  unfold R
  linarith [hL x hx,le_abs_self L]

end Tame

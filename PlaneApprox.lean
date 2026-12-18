module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Approximation by finite affine formulas in the plane

Use tent functions on finitely many balls in the maximum norm. At any point
of the compact set the weighted average approximates the prescribed map.
Keeping the positive denominator as a scale factor leaves each summand
piecewise affine.
-/
namespace Tame
open Set Metric
noncomputable section
local notation "P" => ℝ × ℝ

private def finiteForms (F : P → P) : Prop :=
  ∃ S : Set ((P →L[ℝ] P) × P), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a.1 x + a.2

private theorem finiteForms_add (F G : P → P) (hf : finiteForms F) (hg : finiteForms G) :
    finiteForms (F + G) := by
  obtain ⟨S,fs,es⟩ := hf
  obtain ⟨T,ft,et⟩ := hg
  refine ⟨_,fs.image2 (· + ·) ft,?_⟩
  intro x
  obtain ⟨a,ha,ea⟩ := es x
  obtain ⟨b,hb,eb⟩ := et x
  exact ⟨a+b,mem_image2_of_mem ha hb,by simp [ea,eb,add_add_add_comm]⟩

private theorem tent_forms (δ : ℝ) (y v : P) :
    finiteForms (fun x => max 0 (δ - ‖x - y‖) • v) := by
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : Set (P →L[ℝ] ℝ) := {p,-p,q,-q}
  have fl : L.Finite := by simp [L]
  have norm_choice (x : P) : ∃ a ∈ L, ‖x‖ = a x := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases max_choice |x.1| |x.2| with e|e
    · rcases abs_choice x.1 with h|h
      · exact ⟨p,by simp [L],e.trans h⟩
      exact ⟨-p,by simp [L],e.trans h⟩
    rcases abs_choice x.2 with h|h
    · exact ⟨q,by simp [L],e.trans h⟩
    exact ⟨-q,by simp [L],e.trans h⟩
  let form (a : P →L[ℝ] ℝ) := ((-a).smulRight v,(δ+a y) • v)
  refine ⟨_,(fl.image form).insert 0,?_⟩
  intro x
  rcases max_choice 0 (δ - ‖x - y‖) with h|h
  · exact ⟨0,mem_insert _ _,by simp [h]⟩
  obtain ⟨a,ha,ea⟩ := norm_choice (x-y)
  refine ⟨form a,mem_insert_of_mem _ (mem_image_of_mem form ha),?_⟩
  change max 0 (δ - ‖x-y‖) • v = (-a x) • v + (δ+a y) • v
  rw [h,ea,map_sub,←add_smul]
  congr 1
  ring

theorem plane_approx {K : Set P} (cp : IsCompact K) (f : C(↥K,P))
    {ε : ℝ} (he : 0 < ε) :
    ∃ F : P → P, Continuous F ∧
      (∃ S : Set ((P →L[ℝ] P) × P), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a.1 x + a.2) ∧
      ∀ x : K, ∃ r : ℝ, 0 < r ∧ ‖F x.val - r • f x‖ < r*ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cp
  obtain ⟨δ,hd,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε he
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover (fun y : K => ball y.val δ)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hd⟩)
  let w (y : K) (x : P) := max 0 (δ - ‖x - y.val‖)
  let T (y : K) (x : P) := w y x • f y
  have ct (y : K) : Continuous (T y) :=
    (continuous_const.max (continuous_const.sub
      (continuous_id.sub continuous_const).norm)).smul continuous_const
  refine ⟨∑ y ∈ s, T y,?_,?_,?_⟩
  · exact Finset.sum_induction T Continuous (fun _ _ a b => a.add b)
      continuous_const (fun y _ => ct y)
  · apply Finset.sum_induction T finiteForms finiteForms_add _ (fun y _ => tent_forms δ _ _)
    exact ⟨{0},finite_singleton _,fun x => ⟨0,rfl,by simp⟩⟩
  intro x
  obtain ⟨a,ha,near⟩ := mem_iUnion₂.mp (cov x.property)
  have nn (y : K) : 0 ≤ w y x.val := le_max_left _ _
  have pos : 0 < w a x.val := by
    rw [mem_ball,dist_eq_norm] at near
    exact (sub_pos.mpr near).trans_le (le_max_right _ _)
  refine ⟨∑ y ∈ s, w y x.val,Finset.sum_pos' (fun y _ => nn y) ⟨a,ha,pos⟩,?_⟩
  rw [Finset.sum_apply,Finset.sum_smul,←Finset.sum_sub_distrib,Finset.sum_mul]
  have bound (y : K) (hy : 0 < w y x.val) :
      ‖T y x.val - w y x.val • f x‖ < w y x.val * ε := by
    have d : ‖x.val - y.val‖ < δ := sub_pos.mp ((lt_max_iff.mp hy).resolve_left (lt_irrefl _))
    have close : dist y x < δ := by rw [dist_comm]; exact (dist_eq_norm x.val y.val).trans_lt d
    unfold T
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (nn y)]
    exact mul_lt_mul_of_pos_left ((dist_eq_norm (f y) (f x)).symm.trans_lt (small close)) hy
  refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum ?_ ⟨a,ha,bound a pos⟩)
  intro y _
  rcases (nn y).eq_or_lt with e|p
  · simp [T,←e]
  exact (bound y p).le

end
end Tame

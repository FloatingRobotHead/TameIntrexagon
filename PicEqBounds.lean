module

public import PicEqAxis

@[expose] public section

/-!
# One exponential weight for all records at a test

The station margin is measured before normalization by the lengths
of the perturbed starts. Compactness bounds each ratio of positive
direction coordinates uniformly over all the records of this test.
-/
namespace Tame.Ray.Box.ConeTest
open Set Displacement Split Filter Topology
noncomputable section

def decay (N r : ℝ) : ℝ := Real.exp (-N*r)

theorem decay_pos (N r : ℝ) : 0 < decay N r := Real.exp_pos _

theorem decay_cont (N : ℝ) : Continuous (decay N) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem decay_ratio_bound {σ : ℝ} (hs : 0 < σ) (M : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ r s : ℝ, r + σ ≤ s → M < decay N r / decay N s := by
  filter_upwards [eventually_gt_atTop (M / σ),eventually_gt_atTop (0 : ℝ)] with N hN hn
  intro r s h
  unfold decay
  rw [← Real.exp_sub]
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  have mx := (div_lt_iff₀ hs).mp hN
  have step := mul_le_mul_of_nonneg_left h hn.le
  linarith only [step,mx]

private theorem slope_bound {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {σ : ℝ} (hs : 0 < σ) {u v : Z → ℝ} (cu : Continuous u) (cv : Continuous v)
    (pv : ∀ z, 0 < v z) :
    ∀ᶠ N : ℝ in atTop, ∀ z r s, r + σ ≤ s → u z * decay N s < decay N r * v z := by
  obtain ⟨M,hM⟩ := (isCompact_range (cu.div cv (fun z => (pv z).ne'))).bddAbove
  filter_upwards [decay_ratio_bound hs M] with N h
  intro z r s rs
  exact (div_lt_div_iff₀ (pv z) (decay_pos _ _)).mp
    ((show u z / v z ≤ M from hM ⟨z,rfl⟩).trans_lt (h r s rs))

variable {K : Knot} (D : ConeTest K)

theorem unsigned_cont (reg : D.Regular) (i : Fin 6) :
    Continuous (fun z : D.S => D.unsigned z.val i) := by
  have signed : Continuous (fun z : D.S => D.cols z.val i) := by
    apply continuous_iff_continuousAt.mpr
    exact fun z => (D.cols_cont_at (reg.real _ z.property) i).comp continuous_subtype_val.continuousAt
  have eq : (fun z : D.S => D.unsigned z.val i) =
      (fun z : D.S => (Model.orient i)⁻¹ • D.cols z.val i) := by
    funext z
    exact (inv_smul_smul₀ (Model.orient_ne i) (D.unsigned z.val i)).symm
  rw [eq]
  exact signed.const_smul ((Model.orient i)⁻¹)

private theorem second_pos {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i : Fin 6} (hi : 0 < i) : 0 < (f i).2 := by
  have d := sec.det 0 i hi
  rw [sec.Vy,zero_mul] at d
  exact pos_of_mul_pos_right d sec.Vx.le

private theorem first_pos {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i : Fin 6} (hi : i < 5) : 0 < (f i).1 := by
  have d := sec.det i 5 hi
  rw [sec.Dx,mul_zero] at d
  exact pos_of_mul_pos_left d sec.Dy.le

theorem decay_uniform (reg : D.Regular) (hs : 0 < D.σ) :
    ∀ᶠ N : ℝ in atTop, ∀ z : D.S, ∀ r s : ℝ, ∀ rev : Bool,
      (if rev then s + D.σ ≤ r else r + D.σ ≤ s) →
        NearAxis (D.unsigned z.val) rev (decay N r) (decay N s) := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  have red : ∀ᶠ N : ℝ in atTop, ∀ i : Fin 6, 0 < i →
      ∀ (z : D.S) (r s : ℝ), r + D.σ ≤ s →
        0 < det (decay N r,decay N s) (D.unsigned z.val i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < i
    · have h := slope_bound hs (D.unsigned_cont reg i).fst (D.unsigned_cont reg i).snd
        (fun z => second_pos (D.sectors_at reg z) hi)
      filter_upwards [h] with N hN _ z r s rs
      exact sub_pos.mpr ((mul_comm _ _).trans_lt (hN z r s rs))
    exact Eventually.of_forall (fun _ h => (hi h).elim)
  have blue : ∀ᶠ N : ℝ in atTop, ∀ i : Fin 6, i < 5 →
      ∀ (z : D.S) (r s : ℝ), s + D.σ ≤ r →
        0 < det (D.unsigned z.val i) (decay N r,decay N s) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i < 5
    · have h := slope_bound hs (D.unsigned_cont reg i).snd (D.unsigned_cont reg i).fst
        (fun z => first_pos (D.sectors_at reg z) hi)
      filter_upwards [h] with N hN _ z r s rs
      exact sub_pos.mpr ((hN z s r rs).trans_eq (mul_comm _ _))
    exact Eventually.of_forall (fun _ h => (hi h).elim)
  filter_upwards [red,blue] with N hr hb z r s rev sep
  refine ⟨decay_pos _ _,decay_pos _ _,?_⟩
  cases rev
  · exact fun i hi => hr i hi z r s sep
  · exact fun i hi => hb i hi z r s sep

end
end Tame.Ray.Box.ConeTest

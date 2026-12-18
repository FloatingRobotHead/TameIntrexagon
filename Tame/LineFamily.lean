module

public import Tame.KnotRay
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Distance coordinates for all lines meeting the curve

Represent a line by a point on the knot and a unit direction. Redundant
parameters cost nothing and make compactness immediate. A real coordinate
cannot separate the points of a circle, so every line misses some point.
-/
namespace Tame.Ray
open Metric Set
open scoped RealInnerProductSpace
noncomputable section

def axisLine (A n : Space) := {x | x - A ∈ Submodule.span ℝ {n}}

theorem axisLine_closed (A n : Space) : IsClosed (axisLine A n) :=
  (Submodule.span ℝ {n}).closed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)

theorem axisLine_nonempty (A n : Space) : (axisLine A n).Nonempty :=
  ⟨A,by simp [axisLine]⟩

theorem axis_distance (A n x : Space) (hn : ‖n‖ = 1) :
    infDist x (axisLine A n) = ‖x - A - ⟪x-A,n⟫ • n‖ := by
  have sq (t : ℝ) :
      ‖x - A - t • n‖ ^ 2 = ‖x - A‖ ^ 2 - 2 * (t * ⟪x-A,n⟫) + t^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  apply le_antisymm
  · rw [sub_sub, ← dist_eq_norm]
    apply infDist_le_dist_of_mem
    simp [axisLine,Submodule.smul_mem]
  · rw [le_infDist (axisLine_nonempty A n)]
    intro y hy
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hy
    rw [dist_eq_norm,show x-y = x-A-t • n by rw [ht]; abel]
    nlinarith [sq t,sq ⟪x-A,n⟫,sq_nonneg (t - ⟪x-A,n⟫),norm_nonneg (x-A-t • n)]

theorem off_axis (K : Knot) (A n : Space) (hn : ‖n‖ = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, K.curve s ∉ axisLine A n := by
  by_contra! all
  let f (s : ℝ) := ⟪K.curve s - A,n⟫
  have cf : Continuous f := (K.continuous.sub continuous_const).inner continuous_const
  have eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : K.curve s - A = f s • n := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all s hs)
    unfold f
    rw [← hc,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    simp
  have diff (s t : ℝ) (hs : 0 ≤ s) (st : s < t) (ht : t < 1) : f s ≠ f t := by
    intro e
    apply knot_distinct K st (by linarith)
    exact sub_left_inj.mp ((eq s ⟨hs,by linarith⟩).trans
      ((congrArg (fun y : ℝ => y • n) e).trans (eq t ⟨by linarith,ht.le⟩).symm))
  have ne := diff 0 (1/2) le_rfl (by norm_num) (by norm_num)
  let m := (f 0 + f (1/2))/2
  have mid : m ∈ uIcc (f 0) (f (1/2)) := by
    rw [mem_uIcc]
    unfold m
    rcases ne.lt_or_gt with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have one : f 1 = f 0 := by
    have e : K.curve 1 = K.curve 0 := by simpa using K.periodic 0
    simp [f,e]
  obtain ⟨s,hs,hsm⟩ := intermediate_value_uIcc (a := 0) (b := 1/2) cf.continuousOn mid
  obtain ⟨t,ht,htm⟩ := intermediate_value_uIcc (a := 1/2) (b := 1) cf.continuousOn
    (show m ∈ uIcc (f (1/2)) (f 1) by rw [one,uIcc_comm]; exact mid)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hs
  rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)] at ht
  have t1 : t < 1 := ht.2.lt_of_ne (by
    intro e
    rw [e,one] at htm
    exact ne (by unfold m at htm; linarith))
  have s2 : s < 1/2 := hs.2.lt_of_ne (by
    intro e
    rw [e] at hsm
    exact ne (by unfold m at hsm; linarith))
  exact diff s t hs.1 (s2.trans_le ht.1) t1 (hsm.trans htm.symm)

abbrev LineParam := Time × sphere (0 : Space) 1

def through (K : Knot) (l : LineParam) := axisLine (K.curve l.1) l.2

theorem unit_dir (l : LineParam) : ‖l.2.val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using l.2.property

theorem line_normalization (K : Knot) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ l, ε ≤ lineMass K.curve (through K l) 1) ∧
    Continuous (fun p : LineParam × ℝ => lineCoordinate K.curve (through K p.1) p.2) := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply lineCoordinate_family (L := through K) K.continuous (fun _ => axisLine_closed _ _)
    (fun _ => axisLine_nonempty _ _) (fun l => off_axis K _ _ (unit_dir l))
  have hd (l : LineParam) (x : Space) : infDist x (through K l) =
      ‖x - K.curve l.1.val - ⟪x-K.curve l.1.val,l.2.val⟫ • l.2.val‖ :=
    axis_distance _ _ _ (unit_dir l)
  simp_rw [hd]
  have cc := K.continuous
  fun_prop

theorem line_add_one (K : Knot) (l : LineParam) (t : ℝ) :
    lineCoordinate K.curve (through K l) (t+1) =
      lineCoordinate K.curve (through K l) t + 1 := by
  let d (s : ℝ) := infDist (K.curve s) (through K l)
  have c : Continuous d := (continuous_infDist_pt _).comp K.continuous
  have per (s) : d (s+1) = d s := by simp only [d,K.periodic s]
  have eq := primitive_sub c 1 (t+1)
  have trans := intervalIntegral.integral_comp_add_right (a := 0) (b := t) d 1
  simp only [per,zero_add] at trans
  rw [← trans] at eq
  change primitive d (t+1) - primitive d 1 = primitive d t at eq
  have pos : 0 < primitive d 1 := lineMass_pos K.continuous (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  change primitive d (t+1) / primitive d 1 = primitive d t / primitive d 1 + 1
  rw [sub_eq_iff_eq_add.mp eq,add_div,div_self pos.ne']

/-- The same radius works for both frame gaps, arbitrary lines meeting
the knot, and *all* admissible multipliers. It controls the whole boundary
strips, so it also bounds solutions away from the faces. -/
theorem gap_faces (K : Knot) {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ (l : LineParam) (t : ℝ), t ∈ Icc (0:ℝ) 2 →
      ∀ (h : ℝ), h ∈ Icc (0:ℝ) 1 → ∀ c ∈ Icc (3/4 : ℝ) (5/4),
      let g := lineCoordinate K.curve (through K l) (t+h) -
        lineCoordinate K.curve (through K l) t
      (h ≤ δ → g*c < lo) ∧ (1-δ ≤ h → hi < g*c) := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let m : (LineParam × Icc (0:ℝ) 2) × Time → LineParam × ℝ :=
    fun x => (x.1.1, x.1.2.val + x.2.val)
  have cm : Continuous m := by unfold m; fun_prop
  have cf := (line_normalization K).2.comp cm
  let ε := min (lo/2) ((3/4-hi)/2)
  have ep : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨r,hr,near⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) ε ep
  let δ := min (r/2) (1/4)
  have dr : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨δ,lt_min (by linarith) (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro l t ht h hh c hc
  let y : LineParam × Icc (0:ℝ) 2 := (l,⟨t,ht⟩)
  have atEnd (u : Time) (hu : |h-u.val| ≤ δ) :
      |lineCoordinate K.curve (through K l) (t+h) -
        lineCoordinate K.curve (through K l) (t+u.val)| < ε := by
    rw [← Real.dist_eq]
    refine near (a := (y,⟨h,hh⟩)) (b := (y,u)) ?_
    rw [Prod.dist_eq,dist_self,max_lt_iff,Subtype.dist_eq,Real.dist_eq]
    exact ⟨hr,hu.trans_lt dr⟩
  have upper := min_le_left (lo/2) ((3/4-hi)/2)
  have lower := min_le_right (lo/2) ((3/4-hi)/2)
  dsimp only
  constructor
  · intro hδ
    have e := atEnd 0 (by change |h-0| ≤ δ; rwa [sub_zero,abs_of_nonneg hh.1])
    change |lineCoordinate K.curve (through K l) (t+h) -
      lineCoordinate K.curve (through K l) (t+0)| < ε at e
    rw [add_zero] at e
    have g := (abs_lt.mp e).2.trans_le upper
    nlinarith [hc.1,hc.2]
  · intro hδ
    have e := atEnd 1 (by change |h-1| ≤ δ; rw [abs_of_nonpos (by linarith [hh.2])]; linarith)
    change |lineCoordinate K.curve (through K l) (t+h) -
      lineCoordinate K.curve (through K l) (t+1)| < ε at e
    rw [line_add_one] at e
    have g := (abs_lt.mp e).1
    have L : ε ≤ (3/4-hi)/2 := lower
    nlinarith [hc.1,hc.2]

end
end Tame.Ray

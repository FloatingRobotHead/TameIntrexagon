module

public import Tame.LineFamily
public import Tame.StraightSeparation

@[expose] public section

/-!
# Long gaps in a limiting straight record

A zero distance integral need not shrink the parameter gap. It puts
the entire arc on the limiting line. This suffices both for the cyclic
order of the hits and for the orientation of the changed ray.
-/

namespace Tame.Ray
open Set
noncomputable section

def increase (K : Knot) (l : LineParam) (a h : ℝ) :=
  lineCoordinate K.curve (through K l) (a+h) - lineCoordinate K.curve (through K l) a

variable {K : Knot} {l : LineParam} {t h : ℝ}

theorem arc_of_zero (pos : 0 < h) (zero : increase K l t h = 0) :
    ∀ x ∈ Icc t (t+h), K.curve x ∈ through K l := by
  exact ((lineCoordinate_properties K.continuous (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))).2.2.2 _ _
    (lt_add_of_pos_right _ pos)).mp (sub_eq_zero.mp zero).symm

theorem segment_of_zero (pos : 0 < h) (zero : increase K l t h = 0)
    {x : ℝ} (hx : x ∈ Icc t (t+h)) :
    segment ℝ (K.curve t) (K.curve x) ⊆ range K.curve := by
  have conn := isPreconnected_Icc.image K.curve
    (K.continuous.continuousOn (s := Icc t (t+h)))
  have nv : l.2.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  refine (segment_of_line_component conn (P := K.curve l.1) nv ?_
    (mem_image_of_mem _ (left_mem_Icc.mpr (le_add_of_nonneg_right pos.le)))
    (mem_image_of_mem _ hx)).trans (image_subset_range _ _)
  rintro _ ⟨u,hu,rfl⟩
  exact arc_of_zero pos zero u hu

theorem short_of_segment_gap (zero : increase K l t h = 0)
    {v : ℝ} (pos : 0 < v)
    (gap : ¬segment ℝ (K.curve t) (K.curve (t+v)) ⊆ range K.curve) : h < v := by
  by_contra! h'
  exact gap (segment_of_zero (pos.trans_le h') zero ⟨by linarith,by linarith⟩)

variable {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

/-- The initial gap never reaches the red hit. The final gap never
reaches the blue hit, even when its supporting line is different. -/
theorem Straight.split_order (q : Straight K z a b r s) {h k : ℝ}
    (zeroA : increase K l z.1 h = 0)
    (zeroW : increase K l (z.1.val + z.2.val) k = 0) :
    h < a.val ∧ z.2.val + k < b.val := by
  have sep₁ := q.separated (show (0 : Fin 4) ≠ 1 by decide)
  have sep₂ := q.separated (show (2 : Fin 4) ≠ 3 by decide)
  change ¬segment ℝ (K.curve (z.1.val + z.2.val)) (K.curve (z.1.val + b.val)) ⊆ _ at sep₂
  rw [show z.1.val + b.val = (z.1.val + z.2.val) + (b.val - z.2.val) by ring] at sep₂
  exact ⟨short_of_segment_gap zeroA q.firstGap sep₁,
    by linarith [short_of_segment_gap zeroW (sub_pos.mpr q.thirdGap) sep₂]⟩

/-- The collinearity conclusion alone needs no record or hit assumptions. -/
theorem scalar_of_zero (K : Knot) (ht : 0 < τ) (z : Base τ) {h : Time}
    (onW : second K z ∈ through K l)
    (zero : increase K l z.1 h = 0) :
    ∃ c : ℝ, second K z - travel K (z,h) = c • (second K z - first K z) := by
  rcases h.property.1.eq_or_lt with e|p
  · refine ⟨1,?_⟩
    change second K z - K.curve (z.1.val + h.val) = _
    rw [← e,add_zero,one_smul]; rfl
  have all := arc_of_zero p zero
  have ha : first K z ∈ through K l := all _ ⟨le_rfl,by linarith⟩
  have hu : travel K (z,h) ∈ through K l := all _ ⟨by linarith,le_rfl⟩
  let M := Submodule.span ℝ {l.2.val}
  have hw : second K z - first K z ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem onW ha
  have hv : second K z - travel K (z,h) ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem onW hu
  obtain ⟨u,eu⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨v,ev⟩ := Submodule.mem_span_singleton.mp hv
  have ne : u ≠ 0 := fun h' => secant_nonzero K ht z (by rw [← eu,h',zero_smul])
  exact ⟨v/u,by rw [← eu,← ev,smul_smul,div_mul_cancel₀ _ ne]⟩

/-- The orientation is forced by the missing chord AW, including
when the first gap converges to an entire straight interval. -/
theorem Straight.positive_scalar (q : Straight K z a b r s) {h : Time}
    (onW : second K z ∈ through K l) (zero : increase K l z.1 h = 0) :
    ∃ c : ℝ, 0 < c ∧ second K z - travel K (z,h) = c • (second K z - first K z) := by
  obtain ⟨c,hc⟩ := scalar_of_zero K q.positive z onW zero
  refine ⟨c,?_,hc⟩
  by_contra! hn
  have pos : 0 < h.val := by
    rcases h.property.1.eq_or_lt with e|p
    · have eq : travel K (z,h) = first K z := by unfold travel; simp only [← e,add_zero]; rfl
      rw [eq] at hc
      have neu := secant_nonzero K q.positive z
      have h1 : c = 1 := (smul_left_injective ℝ neu) (by simpa using hc.symm)
      linarith
    exact p
  have seg : segment ℝ (first K z) (travel K (z,h)) ⊆ range K.curve :=
    segment_of_zero pos zero ⟨by linarith,le_rfl⟩
  apply q.base_gap
  apply Subset.trans _ seg
  refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
  have d : 1 ≤ 1-c := by linarith
  rw [segment_eq_image']
  refine ⟨(1-c)⁻¹,⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ d⟩,?_⟩
  have hu : travel K (z,h) - first K z = (1-c) • (second K z - first K z) := by
    rw [sub_smul,one_smul,← hc]; abel
  change first K z + _ • (travel K (z,h) - first K z) = second K z
  rw [hu,inv_smul_smul₀ (by linarith : 1-c ≠ 0)]
  abel

end
end Tame.Ray

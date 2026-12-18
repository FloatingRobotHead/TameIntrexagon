module

public import SweepCrossing

@[expose] public section

/-!
# The rear arc cannot return to the axis at or beyond the first hit

When line growth vanishes, the entire rear arc is a connected subset
of a line. It therefore contains each segment joining a point of the
rear chord to a point of the arc. The time separation of P from this
arc excludes P from every such segment. A compactness argument gives a
single positive growth tolerance valid for all blends of W and Z.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {δ w h v : ℝ} {b : LineParam}

private theorem rear_segment (zero : increase K b w h = 0) (hn : 0 ≤ h)
    {Y F : Space} (hy : Y ∈ segment ℝ (K.curve w) (K.curve (w+h)))
    (hf : F ∈ K.curve '' Icc w (w+h)) :
    segment ℝ Y F ⊆ K.curve '' Icc w (w+h) := by
  rcases hn.eq_or_lt with e|e
  · subst h
    simp only [add_zero,Icc_self,image_singleton,segment_same,mem_singleton_iff] at hy hf
    simp [hy,hf]
  let C := K.curve '' Icc w (w+h)
  have conn : IsPreconnected C := isPreconnected_Icc.image _ K.continuous.continuousOn
  have axis : ∀ X ∈ C, X - K.curve b.1.val ∈ Submodule.span ℝ {b.2.val} := by
    rintro _ ⟨u,hu,rfl⟩
    exact arc_of_zero e zero u hu
  have nv : b.2.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  have lo : K.curve w ∈ C := mem_image_of_mem _ (left_mem_Icc.mpr (by linarith))
  have hi : K.curve (w+h) ∈ C := mem_image_of_mem _ (right_mem_Icc.mpr (by linarith))
  exact segment_of_line_component conn nv axis (segment_of_line_component conn nv axis lo hi hy) hf

private abbrev RearData := ↥(Icc (0:ℝ) 2) × LineParam × (Fin 5 → Time)

theorem rear_exclusion (K : Knot) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (w h v : ℝ) (b : LineParam), w ∈ Icc (0:ℝ) 2 →
      0 ≤ h → h + δ ≤ v → v + δ ≤ 1 → |increase K b w h| < ε →
      ∀ Y ∈ segment ℝ (K.curve w) (K.curve (w+h)),
      ∀ F ∈ K.curve '' Icc w (w+h), K.curve (w+v) ∉ segment ℝ Y F := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let a (q : RearData) := q.1.val
  let t (i : Fin 5) (q : RearData) := (q.2.2 i).val
  have ca : Continuous a := continuous_fst.subtype_val
  have ct (i : Fin 5) : Continuous (t i) :=
    ((continuous_apply i).comp continuous_snd.snd).subtype_val
  let W q := K.curve (a q)
  let Z q := K.curve (a q + t 0 q)
  let P q := K.curve (a q + t 1 q)
  let X q := K.curve (a q + t 2 q)
  let M q := W q + t 3 q • (Z q - W q)
  let R q := M q + t 4 q • (X q - M q)
  have cw : Continuous W := K.continuous.comp ca
  have cz : Continuous Z := K.continuous.comp (ca.add (ct 0))
  have cp : Continuous P := K.continuous.comp (ca.add (ct 1))
  have cx : Continuous X := K.continuous.comp (ca.add (ct 2))
  have cm : Continuous M := cw.add ((ct 3).smul (cz.sub cw))
  have cr : Continuous R := cm.add ((ct 4).smul (cx.sub cm))
  let bad := {q | t 0 q + δ ≤ t 1 q ∧ t 1 q + δ ≤ 1 ∧ t 2 q ≤ t 0 q ∧ R q = P q}
  have compact : IsCompact bad := (IsClosed.inter
    (isClosed_le ((ct 0).add continuous_const) (ct 1))
    ((isClosed_le ((ct 1).add continuous_const) continuous_const).inter
      ((isClosed_le (ct 2) (ct 0)).inter (isClosed_eq cr cp)))).isCompact
  let g (q : RearData) := increase K q.2.1 (a q) (t 0 q)
  have cg : Continuous g := increase_cont continuous_snd.fst ca (ct 0)
  have away : (0:ℝ) ∉ g '' bad := by
    rintro ⟨q,⟨hv,hu,hf,eq⟩,zero⟩
    have vals (i) : t i q ∈ Icc (0:ℝ) 1 := (q.2.2 i).property
    have on : M q ∈ segment ℝ (W q) (Z q) := by
      rw [segment_eq_image']
      exact ⟨_,vals 3,rfl⟩
    have arc : X q ∈ K.curve '' Icc (a q) (a q + t 0 q) :=
      mem_image_of_mem _ ⟨le_add_of_nonneg_right (vals 2).1,add_le_add_right hf _⟩
    have hit : P q ∈ segment ℝ (M q) (X q) := by
      rw [segment_eq_image']
      exact ⟨_,vals 4,eq⟩
    obtain ⟨r,hr,er⟩ := rear_segment (K := K) (w := a q) (b := q.2.1) zero
      (vals 0).1 on arc hit
    exact knot_distinct K (show r < a q + t 1 q by linarith [hr.2])
      (by linarith [hr.1]) er
  obtain ⟨ε,he,inc⟩ := Metric.isOpen_iff.mp
    (compact.image cg).isClosed.isOpen_compl 0 away
  refine ⟨ε,he,?_⟩
  intro w h v b hw hh hv hu small Y hy F hf hit
  rw [segment_eq_image'] at hy hit
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨s,hs,eq⟩ := hit
  let q : RearData := (⟨w,hw⟩,b,![⟨h,hh,by linarith⟩,
    ⟨v,by constructor <;> linarith⟩,⟨f-w,by constructor <;> linarith [hf.1,hf.2]⟩,⟨p,hp⟩,⟨s,hs⟩])
  apply inc (show g q ∈ Metric.ball 0 ε from by
    rw [mem_ball,Real.dist_eq,sub_zero]; exact small)
  refine ⟨q,⟨hv,hu,show f-w ≤ h from by linarith [hf.2],?_⟩,rfl⟩
  have e : X q = K.curve f := by
    change K.curve (w + (f-w)) = K.curve f
    rw [add_sub_cancel]
  unfold R
  rw [e]
  exact eq

end
end Tame.Ray.Box.ScaleArray.Sweep

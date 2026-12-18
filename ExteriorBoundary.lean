module

public import Exterior

/-!
# The old boundary of a compact exterior

On the boundary of a sup norm ball one nonzero signed coordinate
determines a direction chart. Use the norm as an independent coordinate.
This also works at edges and vertices of the cube. The same construction
in a normal square and a local coordinate on the circle give the charts
on the tube, with the opposite sign for the inward direction.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial Metric
noncomputable section

namespace ExteriorBoundary

variable {E : Type} [NormedAddCommGroup E]

theorem norm_pos (u : E) : 0 < ‖((1:ℝ),u)‖ := by
  rw [Prod.norm_def,norm_one]
  exact lt_max_of_lt_left zero_lt_one

/-- The norm of the input is the last coordinate. -/
def polar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    OpenPartialHomeomorph (ℝ × E) (E × ℝ) where
  source := {p | 0 < p.1}
  target := {p | 0 < p.2}
  toFun p := (p.1⁻¹ • p.2, ‖p‖)
  invFun p := (p.2 / ‖((1:ℝ),p.1)‖) • ((1:ℝ),p.1)
  map_source' := by
    intro p hp
    change 0 < p.1 at hp
    change 0 < ‖p‖
    rw [Prod.norm_def,Real.norm_of_nonneg hp.le]
    exact lt_max_of_lt_left hp
  map_target' := by
    intro p hp
    change 0 < p.2 at hp
    change 0 < (p.2 / ‖((1:ℝ),p.1)‖) * 1
    rw [mul_one]
    exact div_pos hp (norm_pos _)
  left_inv' := by
    intro p hp
    change 0 < p.1 at hp
    let q : ℝ × E := (1,p.1⁻¹ • p.2)
    have eq : p.1 • q = p := Prod.ext (mul_one _) (smul_inv_smul₀ hp.ne' _)
    change (‖p‖ / ‖q‖) • q = p
    have h : ‖p‖ / ‖q‖ = p.1 := by
      apply (div_eq_iff (norm_pos _).ne').mpr
      exact (congrArg norm eq).symm.trans (by rw [norm_smul,Real.norm_of_nonneg hp.le])
    rw [h,eq]
  right_inv' := by
    intro p hp
    let r := p.2 / ‖((1:ℝ),p.1)‖
    have pos : 0 < r := div_pos hp (norm_pos _)
    refine Prod.ext ?_ ?_
    · change (r * 1)⁻¹ • (r • p.1) = p.1
      rw [mul_one,inv_smul_smul₀ pos.ne']
    change ‖r • ((1:ℝ),p.1)‖ = p.2
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    exact div_mul_cancel₀ _ (norm_pos _).ne'
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun := by
    have c : ContinuousOn (fun p : ℝ × E => p.1⁻¹) {p | 0 < p.1} :=
      continuous_fst.continuousOn.inv₀ (fun p h => (show 0 < p.1 from h).ne')
    exact (c.smul continuous_snd.continuousOn).prodMk continuous_norm.continuousOn
  continuousOn_invFun := by
    have c : Continuous (fun p : E × ℝ => ((1:ℝ),p.1)) :=
      continuous_const.prodMk continuous_fst
    exact ((continuous_snd.div c.norm (fun _ => (norm_pos _).ne')).smul c).continuousOn

def reverse (E : Type) [NormedAddCommGroup E] : E ≃ₜ E where
  toFun p := -p
  invFun p := -p
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

theorem positive_axis {p : ℝ × E} (hp : p.1 ≠ 0) :
    ∃ e : (ℝ × E) ≃ₜ (ℝ × E), 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact ⟨reverse _,neg_pos.mpr h,fun _ => norm_neg _⟩
  exact ⟨Homeomorph.refl _,h,fun _ => rfl⟩

theorem square_axis {p : ℝ × ℝ} (hp : p ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    let k := Homeomorph.prodComm ℝ ℝ
    obtain ⟨e,a,b⟩ := positive_axis (p := k p) ne
    refine ⟨k.trans e,a,fun x => (b _).trans ?_⟩
    rw [Prod.norm_def,Prod.norm_def]
    exact max_comm _ _
  exact positive_axis h

theorem cube_axis {p : R3} (hp : p ≠ 0) :
    ∃ e : R3 ≃ₜ R3, 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    obtain ⟨e,a,b⟩ := square_axis ne
    let k := ((Homeomorph.prodComm ℝ (ℝ × ℝ)).trans
      (e.prodCongr (Homeomorph.refl ℝ))).trans (Homeomorph.prodAssoc ℝ ℝ ℝ)
    refine ⟨k,a,fun x => ?_⟩
    change ‖((e x.2).1,(e x.2).2,x.1)‖ = ‖x‖
    rw [Prod.norm_def,Prod.norm_def,← max_assoc,← Prod.norm_def (e x.2),b,Prod.norm_def x,max_comm]
  exact positive_axis h


theorem angle (s : T) : ∃ c : OpenPartialHomeomorph T ℝ, s ∈ c.source := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨e,he,eq⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph a
  have h : e a = s := (congrFun eq a).symm.trans ha
  exact ⟨e.symm,h ▸ e.map_source he⟩

def subtract (r : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x-r
  invFun x := x+r
  left_inv := fun _ => sub_add_cancel _ _
  right_inv := fun _ => add_sub_cancel_right _ _
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_id.add continuous_const

theorem cube {x : R3} (ne : x ≠ 0) (R : ℝ) :
    ∃ c : OpenPartialHomeomorph R3 ((ℝ × ℝ) × ℝ), x ∈ c.source ∧
      ∀ p, (c p).2 = R - ‖p‖ := by
  obtain ⟨e,pos,iso⟩ := cube_axis ne
  let f := (Homeomorph.refl (ℝ × ℝ)).prodCongr ((subtract R).trans (reverse ℝ))
  refine ⟨(e.toOpenPartialHomeomorph.trans (polar (ℝ × ℝ))).trans f.toOpenPartialHomeomorph,
    ⟨⟨mem_univ _,pos⟩,mem_univ _⟩,?_⟩
  intro p
  change -(‖e p‖ - R) = _
  rw [neg_sub,iso]

theorem tube {x : Domain} (ne : x.2 ≠ 0) :
    ∃ c : OpenPartialHomeomorph Domain ((ℝ × ℝ) × ℝ), x ∈ c.source ∧
      ∀ p, (c p).2 = ‖p.2‖ - 1 := by
  obtain ⟨e,pos,iso⟩ := square_axis ne
  obtain ⟨c,mem⟩ := angle x.1
  let f := (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.trans
    ((Homeomorph.refl (ℝ × ℝ)).prodCongr (subtract 1))
  refine ⟨(c.prod (e.toOpenPartialHomeomorph.trans (polar ℝ))).trans f.toOpenPartialHomeomorph,
    ⟨⟨mem,mem_univ _,pos⟩,mem_univ _⟩,?_⟩
  intro p
  change ‖e p.2‖ - 1 = _
  rw [iso]

variable {F : Domain → R3} {R : ℝ}

theorem tube_inverse (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ e : OpenPartialHomeomorph R3 Domain, e.source = F '' OpenDouble ∧
      ∀ p ∈ e.source, e p ∈ OpenDouble ∧ F (e p) = p := by
  letI : CompactSpace ↥DoubleTube := isCompact_iff_compactSpace.mp compact_double
  letI : Nonempty ↥OpenDouble := ⟨⟨(0,0),by simp [OpenDouble]⟩⟩
  have op : IsOpen OpenDouble := isOpen_lt continuous_snd.norm continuous_const
  have sub : OpenDouble ⊆ DoubleTube := fun _ h => (show _ < (2:ℝ) from h).le
  have emb : IsEmbedding (DoubleTube.domRestrict F) :=
    ((cf.comp continuous_subtype_val).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))).isEmbedding
  have ee : IsOpenEmbedding (OpenDouble.domRestrict F) :=
    ⟨emb.comp (.inclusion sub),by rw [range_restrict]; exact ho⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : OpenDouble → Domain)
  let j := ee.toOpenPartialHomeomorph _
  have eq : j.target = F '' OpenDouble := by
    simp only [j,IsOpenEmbedding.toOpenPartialHomeomorph_target,range_restrict]
  refine ⟨j.symm.trans i,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    change j.target ∩ j.symm ⁻¹' univ = _
    rw [preimage_univ,inter_univ,eq]
  intro p hp
  exact ⟨(j.symm p).property,j.right_inv hp.1⟩


theorem radial_cut {z : ↥(exterior F R)}
    (e : OpenPartialHomeomorph R3 ((ℝ × ℝ) × ℝ)) (src : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ exterior F R ↔ 0 ≤ (e p).2)
    (strict : ∀ p ∈ e.source, p ∈ inside F R ↔ 0 < (e p).2) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  refine BoundaryChartAt.of_product (D := ∅) e src cut ?_
    (.inl ⟨OpenPartialHomeomorph.refl _,mem_univ _,disjoint_empty _⟩)
  intro p hp
  have h := (cut _ hp).mp p.property
  change (p.val ∉ inside F R) ↔ False ∨ _
  rw [strict _ hp,false_or,not_lt]
  exact ⟨fun a => le_antisymm a h,fun a => a.le⟩

theorem outer {z : ↥(exterior F R)} (cf : Continuous F) (hr : 0 < R)
    (hz : z.val ∉ F '' Tube) (notin : z.val ∉ inside F R) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  have ne : z.val ≠ 0 := fun eq => notin ⟨eq.symm ▸ mem_ball_self hr,hz⟩
  obtain ⟨c,src,coord⟩ := cube ne R
  let e := c.restrOpen _ (compact_tube.image cf).isClosed.isOpen_compl
  refine radial_cut e ⟨src,hz⟩ ?_ ?_
  · intro p hp
    have out : p ∉ F '' OpenTube :=
      fun h => hp.2 (image_mono (show OpenTube ⊆ Tube from
        fun q hq => (show ‖q.2‖ < 1 from hq).le) h)
    change (p ∈ closedBall (0:R3) R ∧ p ∉ F '' OpenTube) ↔ 0 ≤ (c p).2
    rw [and_iff_left out,coord,sub_nonneg,mem_closedBall,dist_zero_right]
  intro p hp
  change (p ∈ ball (0:R3) R ∧ p ∉ F '' Tube) ↔ 0 < (c p).2
  rw [and_iff_left (show p ∉ F '' Tube from hp.2),coord,sub_pos,mem_ball,dist_zero_right]

theorem tube_iff (hi : InjOn F DoubleTube) {p : Domain} (hp : p ∈ OpenDouble)
    {x : R3} (hx : F p = x) :
    (x ∈ F '' Tube ↔ ‖p.2‖ ≤ 1) ∧ (x ∈ F '' OpenTube ↔ ‖p.2‖ < 1) := by
  have same (q : Domain) (hq : ‖q.2‖ ≤ 1) (h : F q = x) : q = p :=
    hi (hq.trans one_lt_two.le) (show ‖p.2‖ < 2 from hp).le (h.trans hx.symm)
  constructor
  · constructor
    · rintro ⟨q,hq,e⟩
      rw [← same q hq e]
      exact hq
    exact fun h => ⟨p,h,hx⟩
  constructor
  · rintro ⟨q,hq,e⟩
    rw [← same q (show ‖q.2‖ < 1 from hq).le e]
    exact hq
  exact fun h => ⟨p,h,hx⟩

theorem inner {z : ↥(exterior F R)} (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (bound : F '' Tube ⊆ ball (0 : R3) R)
    (hz : z.val ∈ F '' Tube) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  obtain ⟨e,src,inv⟩ := tube_inverse cf hi ho
  have mem : z.val ∈ e.source := by
    rw [src]
    exact image_mono (show Tube ⊆ OpenDouble from
      fun p hp => (show ‖p.2‖ ≤ 1 from hp).trans_lt one_lt_two) hz
  have ne : (e z.val).2 ≠ 0 := by
    intro h
    apply z.property.2
    exact ⟨e z.val,by simp [OpenTube,h],(inv _ mem).2⟩
  obtain ⟨c,sc,coord⟩ := tube ne
  let k := (e.trans c).restrOpen _ (show IsOpen (ball (0:R3) R) from isOpen_ball)
  refine radial_cut k ⟨⟨mem,sc⟩,bound hz⟩ ?_ ?_
  · intro p hp
    obtain ⟨m,eq⟩ := inv p hp.1.1
    change (p ∈ closedBall (0:R3) R ∧ p ∉ F '' OpenTube) ↔ 0 ≤ (c (e p)).2
    rw [and_iff_right (ball_subset_closedBall hp.2),(tube_iff hi m eq).2,
      coord,sub_nonneg,not_lt]
  intro p hp
  obtain ⟨m,eq⟩ := inv p hp.1.1
  change (p ∈ ball (0:R3) R ∧ p ∉ F '' Tube) ↔ 0 < (c (e p)).2
  rw [and_iff_right hp.2,(tube_iff hi m eq).1,coord,sub_pos,not_le]

theorem charts (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R) :
    HasBoundaryCharts ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ := by
  intro z hz
  by_cases h : z.val ∈ F '' Tube
  · exact inner cf hi ho bound h
  have hr : 0 < R := dist_nonneg.trans_lt
    (mem_ball.mp (bound (slope_in F 0 0)))
  exact outer cf hr h hz

end ExteriorBoundary

/-- Every presentation inherits old boundary charts directly from
the given double tube and the bound on the compact tube. -/
theorem Presentation.boundary_charts {F : Domain → R3} {R : ℝ} (P : Presentation F R)
    (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R) : HasBoundaryCharts P.openPartᶜ := by
  let e := P.emb.toHomeomorph.trans (Homeomorph.setCongr P.image)
  intro p hp
  refine BoundaryChartAt.pullback (e := e.toOpenPartialHomeomorph)
    (D := ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ) (mem_univ _) (fun _ _ => Iff.rfl) ?_
  exact ExteriorBoundary.charts cf hi ho bound _ hp

end
end WeakSakuma
end

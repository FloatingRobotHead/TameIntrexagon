module
public import PunctureBase

/-!
# Coverings of punctured balls in dimension three

Removing opposite axial rays gives two star-convex open sets. Their
intersection is connected, so lifts agreeing at one point glue to a
section of the covering. In a half-space, removing a boundary point
from the ball leaves a star-convex set.
-/
@[expose] public section
namespace WeakSakuma.LocalTrivial
open Set Topology Function Metric
noncomputable section

section Glue
variable {X Y : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace Y]
    {A B U : Set X} {p : Y → ↥U}

private theorem patch (op : IsOpen A) [ContractibleSpace ↥A] (sub : A ⊆ U)
    (cov : IsCoveringMap p) {x : X} (hx : x ∈ A) {y : Y} (hy : (p y).val = x) :
    ∃ s : X → Y, ContinuousOn s A ∧ s x = y ∧ ∀ z ∈ A, (p (s z)).val = z := by
  letI : LocallyPathConnectedSpace ↥A := op.locallyPathConnectedSpace
  let f : C(↥A,↥U) := ⟨Set.inclusion sub,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨g,⟨gx,proj⟩,_⟩ := cov.existsUnique_continuousMap_lifts f ⟨x,hx⟩ y (Subtype.ext hy)
  let s := extend (fun z : ↥A => z.val) g (fun _ => y)
  have onA (z : ↥A) : s z.val = g z := Subtype.val_injective.extend_apply _ _ _
  refine ⟨s,?_,(onA ⟨x,hx⟩).trans gx,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show A.domRestrict s = g from funext onA).symm ▸ g.continuous
  intro z hz
  rw [show s z = g ⟨z,hz⟩ from onA ⟨z,hz⟩]
  exact congrArg Subtype.val (congrFun proj ⟨z,hz⟩)

theorem of_union (oa : IsOpen A) (ob : IsOpen B)
    [ContractibleSpace ↥A] [ContractibleSpace ↥B] (inter : IsConnected (A ∩ B)) :
    LocalTrivial ↥(A ∪ B) := by
  classical
  intro Y _ p cov onto
  obtain ⟨⟨x,ha,hb⟩,conn⟩ := inter
  obtain ⟨y,hy⟩ := onto ⟨x,Or.inl ha⟩
  obtain ⟨s,cs,sx,ps⟩ := patch oa subset_union_left cov ha (congrArg Subtype.val hy)
  obtain ⟨t,ct,tx,pt⟩ := patch ob subset_union_right cov hb (congrArg Subtype.val hy)
  have same : EqOn s t (A ∩ B) :=
    cov.eqOn_of_comp_eqOn conn (cs.mono inter_subset_left) (ct.mono inter_subset_right)
      (fun z hz => Subtype.ext ((ps z hz.1).trans (pt z hz.2).symm)) ⟨ha,hb⟩ (sx.trans tx.symm)
  let u (z : X) := if z ∈ A then s z else t z
  have sa : EqOn u s A := fun z hz => if_pos hz
  have tb : EqOn u t B := by
    intro z hz
    by_cases h : z ∈ A
    · exact (sa h).trans (same ⟨h,hz⟩)
    exact if_neg h
  refine ⟨(A ∪ B).domRestrict u,continuousOn_iff_continuous_domRestrict.mp
    ((cs.congr sa).union_of_isOpen (ct.congr tb) oa ob),?_⟩
  rintro ⟨z,hz⟩
  apply Subtype.ext
  change (p (u z)).val = z
  rcases hz with a|b
  · rw [sa a,ps z a]
  rw [tb b,pt z b]

end Glue

theorem halfBall (x : HalfSpace3) (hx : x.val.2 = 0) {r : ℝ} (hr : 0 < r) :
    LocalTrivial ↥(Metric.ball x r \ {x}) := by
  let U := Metric.ball x r \ {x}
  let E := {z : Plane × ℝ | z ∈ Metric.ball x.val r ∧ 0 ≤ z.2 ∧ z ≠ x.val}
  let c : Plane × ℝ := (x.val.1,r/2)
  have hc : c ∈ E := by
    refine ⟨?_,(half_pos hr).le,fun h => (half_pos hr).ne' ((congrArg Prod.snd h).trans hx)⟩
    simp only [c,mem_ball,Prod.dist_eq,dist_self,hx,Real.dist_eq,sub_zero,
      abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr)
  have cv : StarConvex ℝ c E := by
    intro y hy a b ha hb hab
    rcases ha.eq_or_lt with h|h
    · subst a
      rw [zero_add] at hab
      simp only [hab,zero_smul,zero_add,one_smul]
      exact hy
    have height : 0 < (a • c + b • y).2 :=
      add_pos_of_pos_of_nonneg (mul_pos h (half_pos hr)) (mul_nonneg hb hy.2.1)
    exact ⟨convex_ball _ _ hc.1 hy.1 ha hb hab,height.le,
      fun eq => height.ne' ((congrArg Prod.snd eq).trans hx)⟩
  letI : ContractibleSpace ↥E := cv.contractibleSpace ⟨c,hc⟩
  let v : ↥U → Plane × ℝ := fun y => y.val.val
  have emb : IsEmbedding v := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have eq : range v = E := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.property.1,y.val.property,fun h => y.property.2 (Subtype.ext h)⟩
    rintro ⟨hb,hz,ne⟩
    exact ⟨⟨⟨z,hz⟩,hb,fun h => ne (congrArg Subtype.val h)⟩,rfl⟩
  intro Y _ p cov onto
  have h : LocalTrivial ↥E := by apply contractible
  exact homeomorph h (emb.toHomeomorph.trans (Homeomorph.setCongr eq)).symm p cov onto

private def slit (x : R3) (r t : ℝ) : Set R3 :=
  Metric.ball x r ∩ {y | y.2 ≠ x.2 ∨ 0 < t * (y.1-x.1)}

private theorem slit_open (x : R3) (r t : ℝ) : IsOpen (slit x r t) :=
  isOpen_ball.inter ((isOpen_ne_fun continuous_snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.sub continuous_const))))

private theorem slit_contractible (x : R3) {r t : ℝ} (nt : t ≠ 0) (ht : |t| < r) :
    ContractibleSpace ↥(slit x r t) := by
  let c : R3 := (x.1+t,x.2)
  have hc : c ∈ slit x r t := by
    refine ⟨?_,Or.inr ?_⟩
    · simp only [c,mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_left]
      exact max_lt ht ((abs_nonneg _).trans_lt ht)
    change 0 < t * (x.1+t-x.1)
    rw [add_sub_cancel_left]
    exact mul_self_pos.mpr nt
  refine StarConvex.contractibleSpace (x := c) ?_ ⟨c,hc⟩
  intro y hy a b ha hb hab
  refine ⟨convex_ball _ _ hc.1 hy.1 ha hb hab,?_⟩
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [add_zero] at hab
    rw [hab,one_smul,zero_smul,add_zero]
    exact hc.2
  rcases hy.2 with off|side
  · left
    intro eq
    have zero : b • (y.2 - x.2) = 0 := by
      rw [smul_sub,sub_eq_zero]
      apply add_left_cancel (a := a • x.2)
      rw [← add_smul,hab,one_smul]
      exact eq
    exact off (sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left h.ne'))
  right
  change 0 < t * (a * (x.1+t) + b * y.1 - x.1)
  have formula : t * (a * (x.1+t) + b * y.1 - x.1) =
      a * (t*t) + b * (t*(y.1-x.1)) := by
    rw [eq_sub_of_add_eq hab]
    ring
  rw [formula]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg _)) (mul_pos h side)

private theorem off_axis (x : R3) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball x r ∩ {y : R3 | y.2 ≠ x.2}) := by
  let f : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ Plane)
  let g : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ Plane)
  let A := Metric.ball x r ∩ {z : R3 | x.2.1 < z.2.1}
  let B := Metric.ball x r ∩ {z : R3 | x.2.2 < z.2.2}
  let C := Metric.ball x r ∩ {z : R3 | z.2.1 < x.2.1}
  let D := Metric.ball x r ∩ {z : R3 | z.2.2 < x.2.2}
  have ca : IsPreconnected A :=
    ((convex_ball x r).inter (convex_halfSpace_gt f.isLinear x.2.1)).isPreconnected
  have cb : IsPreconnected B :=
    ((convex_ball x r).inter (convex_halfSpace_gt g.isLinear x.2.2)).isPreconnected
  have cc : IsPreconnected C :=
    ((convex_ball x r).inter (convex_halfSpace_lt f.isLinear x.2.1)).isPreconnected
  have cd : IsPreconnected D :=
    ((convex_ball x r).inter (convex_halfSpace_lt g.isLinear x.2.2)).isPreconnected
  let y (a b : ℝ) : R3 := (x.1,x.2.1+a,x.2.2+b)
  have close (a b : ℝ) (ha : |a| < r) (hb : |b| < r) : y a b ∈ Metric.ball x r := by
    simp only [y,mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_left]
    exact max_lt hr (max_lt ha hb)
  have hp := half_pos hr
  have pos : |r/2| < r := by rw [abs_of_pos hp]; exact half_lt_self hr
  have neg : |-(r/2)| < r := by rw [abs_neg]; exact pos
  have ab : IsPreconnected (A ∪ B) := ca.union (y (r/2) (r/2))
    ⟨close _ _ pos pos,lt_add_of_pos_right _ hp⟩
    ⟨close _ _ pos pos,lt_add_of_pos_right _ hp⟩ cb
  have cd' : IsPreconnected (C ∪ D) := cc.union (y (-(r/2)) (-(r/2)))
    ⟨close _ _ neg neg,add_lt_of_neg_right _ (neg_lt_zero.mpr hp)⟩
    ⟨close _ _ neg neg,add_lt_of_neg_right _ (neg_lt_zero.mpr hp)⟩ cd
  have mix : y (r/2) (-(r/2)) ∈ (A ∪ B) ∩ (C ∪ D) :=
    ⟨Or.inl ⟨close _ _ pos neg,lt_add_of_pos_right _ hp⟩,
      Or.inr ⟨close _ _ pos neg,add_lt_of_neg_right _ (neg_lt_zero.mpr hp)⟩⟩
  have eq : Metric.ball x r ∩ {z : R3 | z.2 ≠ x.2} = (A ∪ B) ∪ (C ∪ D) := by
    ext z
    constructor
    · rintro ⟨hz,n⟩
      rcases lt_trichotomy z.2.1 x.2.1 with l|e|g'
      · exact Or.inr (Or.inl ⟨hz,l⟩)
      · rcases lt_or_gt_of_ne (show z.2.2 ≠ x.2.2 from fun h => n (Prod.ext e h)) with l|g'
        · exact Or.inr (Or.inr ⟨hz,l⟩)
        exact Or.inl (Or.inr ⟨hz,g'⟩)
      exact Or.inl (Or.inl ⟨hz,g'⟩)
    rintro ((⟨hz,h⟩|⟨hz,h⟩)|(⟨hz,h⟩|⟨hz,h⟩))
    · exact ⟨hz,fun e => (ne_of_gt h) (congrArg Prod.fst e)⟩
    · exact ⟨hz,fun e => (ne_of_gt h) (congrArg Prod.snd e)⟩
    · exact ⟨hz,fun e => (ne_of_lt h) (congrArg Prod.fst e)⟩
    exact ⟨hz,fun e => (ne_of_lt h) (congrArg Prod.snd e)⟩
  rw [eq]
  exact ⟨⟨_,Or.inl mix.1⟩,ab.union _ mix.1 mix.2 cd'⟩

theorem ball (x : R3) {r : ℝ} (hr : 0 < r) :
    LocalTrivial ↥(Metric.ball x r \ {x}) := by
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have lt : |t| < r := by rw [abs_of_pos ht]; exact half_lt_self hr
  letI : ContractibleSpace ↥(slit x r t) := slit_contractible x ht.ne' lt
  letI : ContractibleSpace ↥(slit x r (-t)) := slit_contractible x (neg_ne_zero.mpr ht.ne')
    (by rw [abs_neg]; exact lt)
  have union : Metric.ball x r \ {x} = slit x r t ∪ slit x r (-t) := by
    ext y
    constructor
    · rintro ⟨hy,n⟩
      rcases lt_trichotomy y.1 x.1 with l|e|g
      · exact Or.inr ⟨hy,Or.inr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) (sub_neg.mpr l))⟩
      · exact Or.inl ⟨hy,Or.inl (fun k => n (Prod.ext e k))⟩
      exact Or.inl ⟨hy,Or.inr (mul_pos ht (sub_pos.mpr g))⟩
    have avoid (a : ℝ) (h : y ∈ slit x r a) : y ≠ x := by
      rintro rfl
      simpa using h.2
    exact fun h => h.elim (fun h => ⟨h.1,avoid _ h⟩) (fun h => ⟨h.1,avoid _ h⟩)
  have inter : slit x r t ∩ slit x r (-t) =
      Metric.ball x r ∩ {y : R3 | y.2 ≠ x.2} := by
    ext y
    simp only [slit,mem_inter_iff,mem_setOf_eq,neg_mul,neg_pos]
    grind
  rw [union]
  intro Y _ p cov onto
  exact of_union (slit_open x r t) (slit_open x r (-t))
    (by rw [inter]; exact off_axis x hr) p cov onto

end
end WeakSakuma.LocalTrivial
end

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Endpoint contacts for a planar arc

Choose the first or last zero according to the sign at the endpoint to be
replaced. The entire interval between those zeros may have zero height.
In particular the contact used for one choice of sign need not serve for
the other choice.
-/
namespace Tame.Arc
open Set Filter Topology

private theorem extreme_contacts {r s m : ℝ} (x f : ℝ → ℝ) (cx : Continuous x)
    (rs : r < s) (pr : 0 < x r) (ns : x s < 0)
    (ends : ∀ z ∈ Icc r s, x z = 0 →
      ((∀ t ∈ Ico r z, x t ≠ 0) ∨ (∀ t ∈ Ioc z s, x t ≠ 0)) →
      0 < f z ∧ f z < m) :
    (∃ z ∈ Ioo r s, x z = 0 ∧ 0 < f z ∧ f z < m ∧
      z ∈ closure {t | t ∈ Ioo r s ∧ 0 < x t}) ∧
    (∃ z ∈ Ioo r s, x z = 0 ∧ 0 < f z ∧ f z < m ∧
      z ∈ closure {t | t ∈ Ioo r s ∧ x t < 0}) := by
  let E := Icc r s ∩ x ⁻¹' {0}
  have compact : IsCompact E := isCompact_Icc.inter_right (isClosed_singleton.preimage cx)
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc' rs.le cx.continuousOn
    (show (0:ℝ) ∈ Icc (x s) (x r) from ⟨ns.le,pr.le⟩)
  have ne : E.Nonempty := ⟨p,hp,eq⟩
  have int {z} (hz : z ∈ E) : z ∈ Ioo r s := by
    have e : x z = 0 := hz.2
    exact ⟨hz.1.1.lt_of_ne (fun h => pr.ne' (h.symm ▸ e)),
      hz.1.2.lt_of_ne (fun h => ns.ne (h ▸ e))⟩
  constructor
  · obtain ⟨z,hz,least⟩ := compact.exists_isLeast ne
    have zi := int hz
    have first : ∀ t ∈ Ico r z, x t ≠ 0 := fun t ht eq =>
      (least (show t ∈ E from ⟨⟨ht.1,ht.2.le.trans zi.2.le⟩,eq⟩)).not_gt ht.2
    obtain ⟨a,b⟩ := ends z hz.1 hz.2 (.inl first)
    refine ⟨z,zi,hz.2,a,b,?_⟩
    have cl : z ∈ closure (Ioo r z) := by
      rw [closure_Ioo zi.1.ne]
      exact ⟨zi.1.le,le_rfl⟩
    refine closure_mono (s := Ioo r z) ?_ cl
    intro t ht
    refine ⟨⟨ht.1,ht.2.trans zi.2⟩,lt_of_not_ge ?_⟩
    intro bad
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' ht.1.le cx.continuousOn
      (show (0:ℝ) ∈ Icc (x t) (x r) from ⟨bad,pr.le⟩)
    exact first y ⟨hy.1,hy.2.trans_lt ht.2⟩ ey
  · obtain ⟨z,hz,greatest⟩ := compact.exists_isGreatest ne
    have zi := int hz
    have last : ∀ t ∈ Ioc z s, x t ≠ 0 := fun t ht eq =>
      (greatest (show t ∈ E from ⟨⟨zi.1.le.trans ht.1.le,ht.2⟩,eq⟩)).not_gt ht.1
    obtain ⟨a,b⟩ := ends z hz.1 hz.2 (.inr last)
    refine ⟨z,zi,hz.2,a,b,?_⟩
    have cl : z ∈ closure (Ioo z s) := by
      rw [closure_Ioo zi.2.ne]
      exact ⟨le_rfl,zi.2.le⟩
    refine closure_mono (s := Ioo z s) ?_ cl
    intro t ht
    refine ⟨⟨zi.1.trans ht.1,ht.2⟩,lt_of_not_ge ?_⟩
    intro bad
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' ht.2.le cx.continuousOn
      (show (0:ℝ) ∈ Icc (x s) (x t) from ⟨ns.le,bad⟩)
    exact last y ⟨ht.1.trans_le hy.1,hy.2⟩ ey

/-- The chord from the chosen point to the fixed endpoint meets the axis
at a strictly intermediate station. The last inequality on the chosen point
keeps it off the prescribed line through the station m. -/
theorem contacts {r s m : ℝ} (x f : ℝ → ℝ) (cx : Continuous x) (cf : Continuous f)
    (rs : r < s) (pr : 0 < x r) (ns : x s < 0)
    (ends : ∀ z ∈ Icc r s, x z = 0 →
      ((∀ t ∈ Ico r z, x t ≠ 0) ∨ (∀ t ∈ Ioc z s, x t ≠ 0)) →
      0 < f z ∧ f z < m)
    (w g c : ℝ) :
    ∃ z ∈ Ioo r s, ∃ β : ℝ, 0 < β ∧ β < 1 ∧ (1-β)*x z + β*g = 0 ∧
      0 < (1-β)*f z + β*w ∧ (1-β)*f z + β*w < m ∧ f z - c*x z < m ∧
      (g = 0 → z ∈ closure {z' | z' ∈ Ioo r s ∧ 0 < x z'}) := by
  obtain ⟨⟨p,ip,xp,lp,hp,cp⟩,⟨q,_,xq,lq,hq,cq⟩⟩ := extreme_contacts x f cx rs pr ns ends
  by_cases g0 : g = 0
  · let y := fun β : ℝ => (1-β)*f p + β*w
    have cy : Continuous y :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have lim : Tendsto y (𝓝[>] 0) (𝓝 (f p)) := by
      simpa [y] using (cy.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨β,⟨l,h⟩,b⟩ := (((lim.eventually_const_lt lp).and (lim.eventually_lt_const hp)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one))).exists
    exact ⟨p,ip,β,b.1,b.2,by simp [g0,xp],l,h,by simpa [xp] using hp,fun _ => cp⟩
  have choose : ∃ z, x z = 0 ∧ 0 < f z ∧ f z < m ∧
      z ∈ closure {t | t ∈ Ioo r s ∧ x t * g < 0} := by
    rcases lt_or_gt_of_ne g0 with ng|pg
    · refine ⟨p,xp,lp,hp,closure_mono ?_ cp⟩
      exact fun _ ht => ⟨ht.1,mul_neg_of_pos_of_neg ht.2 ng⟩
    refine ⟨q,xq,lq,hq,closure_mono ?_ cq⟩
    exact fun _ ht => ⟨ht.1,mul_neg_of_neg_of_pos ht.2 pg⟩
  obtain ⟨z,xz,lz,hz,cl⟩ := choose
  let B := fun t => x t / (x t - g)
  have bx : Tendsto B (𝓝 z) (𝓝 0) := by
    have tx : Tendsto x (𝓝 z) (𝓝 0) := xz ▸ cx.tendsto z
    have tg : Tendsto (fun _ : ℝ => g) (𝓝 z) (𝓝 g) := tendsto_const_nhds
    simpa [B,Pi.div_def,Pi.sub_def] using tx.div (tx.sub tg) (by simpa using g0)
  let y := fun t => (1-B t)*f t + B t*w
  have lim : Tendsto y (𝓝 z) (𝓝 (f z)) := by
    have tw : Tendsto (fun _ : ℝ => w) (𝓝 z) (𝓝 w) := tendsto_const_nhds
    have one : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝 z) (𝓝 1) := tendsto_const_nhds
    simpa [y,Pi.sub_def,Pi.mul_def,Pi.add_def] using
      ((one.sub bx).mul (cf.tendsto z)).add (bx.mul tw)
  have other : ∀ᶠ t in 𝓝 z, f t - c*x t < m :=
    ((cf.sub (continuous_const.mul cx)).tendsto z).eventually_lt_const (by simpa [xz] using hz)
  obtain ⟨t,⟨ht,sg⟩,l,h,o⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
    ((lim.eventually_const_lt lz).and ((lim.eventually_lt_const hz).and other))).exists
  have div : 0 < B t ∧ B t < 1 ∧ x t - g ≠ 0 := by
    rcases mul_neg_iff.mp sg with ⟨pt,ng⟩ | ⟨nt,pg⟩
    · have pos := sub_pos.mpr (ng.trans pt)
      exact ⟨div_pos pt pos,(div_lt_one pos).mpr (by linarith),pos.ne'⟩
    · have neg := sub_neg.mpr (nt.trans pg)
      exact ⟨div_pos_of_neg_of_neg nt neg,(div_lt_one_of_neg neg).mpr (by linarith),neg.ne⟩
  refine ⟨t,ht,B t,div.1,div.2.1,?_,l,h,o,fun eq => (g0 eq).elim⟩
  have e : B t * (x t - g) = x t := div_mul_cancel₀ _ div.2.2
  linarith only [e]

/-- The parameter from the positive to the negative side can run in
either direction. Reflection preserves the access to the chosen zero. -/
theorem contacts_unordered {r s m : ℝ} (x f : ℝ → ℝ) (cx : Continuous x) (cf : Continuous f)
    (rs : r ≠ s) (pr : 0 < x r) (ns : x s < 0)
    (ends : ∀ z ∈ uIcc r s, x z = 0 →
      ((∀ t ∈ uIcc r z, t ≠ z → x t ≠ 0) ∨ (∀ t ∈ uIcc z s, t ≠ z → x t ≠ 0)) →
      0 < f z ∧ f z < m)
    (w g c : ℝ) :
    ∃ z ∈ uIoo r s, ∃ β : ℝ, 0 < β ∧ β < 1 ∧ (1-β)*x z + β*g = 0 ∧
      0 < (1-β)*f z + β*w ∧ (1-β)*f z + β*w < m ∧ f z - c*x z < m ∧
      (g = 0 → z ∈ closure {z' | z' ∈ uIoo r s ∧ 0 < x z'}) := by
  rcases lt_or_gt_of_ne rs with l|l
  · simp only [uIoo_of_lt l]
    rw [uIcc_of_le l.le] at ends
    refine contacts x f cx cf l pr ns ?_ w g c
    intro z hz xz e
    apply ends z hz xz
    rw [uIcc_of_le hz.1,uIcc_of_le hz.2]
    exact e.imp
      (fun first t ht ne => first t ⟨ht.1,ht.2.lt_of_ne ne⟩)
      (fun last t ht ne => last t ⟨ht.1.lt_of_ne ne.symm,ht.2⟩)
  simp only [uIoo_of_ge l.le]
  rw [uIcc_of_ge l.le] at ends
  have reflect : ∀ z ∈ Icc (-r) (-s), x (-z) = 0 →
      ((∀ t ∈ Ico (-r) z, x (-t) ≠ 0) ∨ (∀ t ∈ Ioc z (-s), x (-t) ≠ 0)) →
      0 < f (-z) ∧ f (-z) < m := by
    intro z hz xz e
    have sz : s ≤ -z := by linarith [hz.2]
    have zr : -z ≤ r := by linarith [hz.1]
    apply ends (-z) ⟨sz,zr⟩ xz
    rw [uIcc_of_ge zr,uIcc_of_ge sz]
    rcases e with a|a
    · left
      intro t ht ne
      have h := ht.1.lt_of_ne ne.symm
      simpa only [neg_neg] using a (-t) ⟨neg_le_neg ht.2,by linarith⟩
    · right
      intro t ht ne
      have h := ht.2.lt_of_ne ne
      simpa only [neg_neg] using a (-t) ⟨by linarith,neg_le_neg ht.1⟩
  obtain ⟨z,hz,β,pβ,bβ,cross,a,b,off,approach⟩ :=
    contacts (fun t => x (-t)) (fun t => f (-t)) (cx.comp continuous_neg)
      (cf.comp continuous_neg) (neg_lt_neg l) (by simpa only [neg_neg] using pr)
      (by simpa only [neg_neg] using ns) reflect w g c
  have back (t) (ht : t ∈ Ioo (-r) (-s)) : -t ∈ Ioo s r :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨-z,back z hz,β,pβ,bβ,cross,a,b,off,?_⟩
  intro e
  have cl := image_closure_subset_closure_image (f := fun t : ℝ => -t) continuous_neg
    (mem_image_of_mem _ (approach e))
  refine closure_mono ?_ cl
  rintro _ ⟨t,⟨ht,xt⟩,rfl⟩
  exact ⟨back t ht,xt⟩

end Tame.Arc

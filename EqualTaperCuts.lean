module

public import CommonRecord
public import EqualTaperArc

@[expose] public section

/-! The common section has one lift between two prescribed cuts.
Choose the cuts inside short neighborhoods, so that only the two
added intervals have to be modified. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {P I : Set Space} {ε : ℝ}

theorem taper_lift (hi : SectionInterval K P I) (cp : IsClosed P) {x : ℝ}
    (off : K.curve x ∉ I) :
    ∃ a b, x < a ∧ a < b ∧ b < x+1 ∧ I = K.curve '' Icc a b := by
  let B := Icc x (x+1) ∩ K.curve ⁻¹' I
  have sub : I ⊆ range K.curve := by
    obtain ⟨_,_,lift,_,_⟩ := hi
    rw [lift]
    exact image_subset_range _ _
  have repr : I = K.curve '' B := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨s,rfl⟩ := sub hy
      let t := s - (⌊s-x⌋ : ℝ)
      have et : K.curve t = K.curve s := by
        simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := s) ⌊s-x⌋
      exact ⟨t,⟨⟨by unfold t; linarith [Int.floor_le (s-x)],
        by unfold t; linarith [Int.lt_floor_add_one (s-x)]⟩,show K.curve t ∈ I from et.symm ▸ hy⟩,et⟩
    rintro _ ⟨_,h,rfl⟩
    exact h.2
  have non : ¬ I.Subsingleton := hi.choose_spec.2.2.2
  rw [repr] at non
  obtain ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,ne⟩ := Set.not_subsingleton_iff.mp non
  have compact : IsCompact B :=
    isCompact_Icc.inter_right ((hi.isClosed cp).preimage K.continuous)
  obtain ⟨a,ha,lo⟩ := compact.exists_isMinOn ⟨s,hs⟩ continuous_id.continuousOn
  obtain ⟨b,hb,up⟩ := compact.exists_isMaxOn ⟨t,ht⟩ continuous_id.continuousOn
  have ab : a < b := by
    refine lt_of_le_of_ne (lo hb) fun e => ne (congrArg K.curve ?_)
    exact (show s ≤ b from up hs).trans_eq e.symm |>.trans (lo ht) |>.antisymm
      ((show t ≤ b from up ht).trans_eq e.symm |>.trans (lo hs))
  have xa : x < a := ha.1.1.lt_of_ne fun eq => off (eq.symm ▸ (show K.curve a ∈ I from ha.2))
  have bx : b < x+1 := hb.1.2.lt_of_ne fun eq => by
    have atb : K.curve b ∈ I := hb.2
    rw [eq,K.periodic] at atb
    exact off atb
  have arc := hi.in_turn cp off (s := a) (y := b) ha.2 hb.2 ⟨xa,ab.trans bx⟩ ⟨xa.trans ab,bx⟩
  rw [uIcc_of_le ab.le] at arc
  refine ⟨a,b,xa,ab,bx,?_⟩
  apply Subset.antisymm
  · rw [repr]
    exact image_mono fun y hy => ⟨lo hy,up hy⟩
  exact image_subset_iff.mpr arc

theorem taper_cuts (hi : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (pos : 0 < ε) {S : Set Space} (op : IsOpen S) (sub : I ⊆ S) {x : ℝ} (off : K.curve x ∉ I) :
    ∃ l a b r, l < a ∧ a < b ∧ b < r ∧ r < l+1 ∧ I = K.curve '' Icc a b ∧
      K.curve '' Icc l r ⊆ S ∧
      0 < E.H (K.curve l) - E.d ∧ E.H (K.curve r) - E.d < 0 ∧
      (∀ s ∈ Icc l a, |E.H (K.curve s) - E.d| < ε) ∧
      (∀ s ∈ Icc b r, |E.H (K.curve s) - E.d| < ε) := by
  have cp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  obtain ⟨a,b,xa,ab,bx,eq⟩ := taper_lift hi cp off
  have ha : K.curve a ∈ I := eq.symm ▸ mem_image_of_mem _ (left_mem_Icc.mpr ab.le)
  have hb : K.curve b ∈ I := eq.symm ▸ mem_image_of_mem _ (right_mem_Icc.mpr ab.le)
  have near (y) (hy : K.curve y ∈ I) :
      ∀ᶠ s in 𝓝 y, |E.H (K.curve s) - E.d| < ε := by
    have pl := hi.on_plane hy
    rw [E.plane] at pl
    have c := ((E.H.continuous_of_finiteDimensional.comp K.continuous).sub (continuous_const
      (y := E.d))).abs
    exact (c.tendsto y).eventually_lt_const (by
      simpa [show E.H (K.curve y) = E.d from pl] using pos)
  obtain ⟨l₀,u,⟨la,au⟩,left⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((near _ ha).and (K.continuous.continuousAt (op.mem_nhds (sub ha)))).and (lt_mem_nhds xa))
  obtain ⟨w,r₀,⟨wb,br⟩,right⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((near _ hb).and (K.continuous.continuousAt (op.mem_nhds (sub hb)))).and (gt_mem_nhds bx))
  obtain ⟨s,ls,sa⟩ := exists_between la
  obtain ⟨t,bt,tr⟩ := exists_between br
  have xs := (left (show s ∈ Ioo l₀ u from ⟨ls,sa.trans au⟩)).2
  have tx := (right (show t ∈ Ioo w r₀ from ⟨wb.trans bt,tr⟩)).2
  have sout : K.curve s ∉ I := by
    rw [eq]
    rintro ⟨q,⟨aq,qb⟩,e⟩
    exact knot_distinct K (sa.trans_le aq) (by linarith) e.symm
  have tout : K.curve t ∉ I := by
    rw [eq]
    rintro ⟨q,⟨aq,qb⟩,e⟩
    exact knot_distinct K (qb.trans_lt bt) (by linarith) e
  obtain ⟨q,sq,qa⟩ := exists_between sa
  obtain ⟨p,bp,pt⟩ := exists_between bt
  obtain ⟨l,hl,high⟩ := (ini s q a ⟨sq,qa,by linarith⟩ sout ha).1
  obtain ⟨r,hr,low⟩ := (term t p b ⟨bp,pt,by linarith⟩ tout hb).1
  rw [uIoo_of_lt sa] at hl
  rw [uIoo_of_gt bt] at hr
  have L (y) (hy : y ∈ Icc l a) := (left ⟨(ls.trans hl.1).trans_le hy.1,hy.2.trans_lt au⟩).1
  have R (y) (hy : y ∈ Icc b r) := (right ⟨wb.trans_le hy.1,hy.2.trans_lt (hr.2.trans tr)⟩).1
  refine ⟨l,a,b,r,hl.2,ab,hr.1,by linarith [hl.1,hr.2],eq,?_,sub_pos.mpr high,
    sub_neg.mpr (by simpa using low),fun y h => (L y h).1,fun y h => (R y h).1⟩
  rintro _ ⟨u,⟨lu,ur⟩,rfl⟩
  rcases le_total u a with ua|au
  · exact (L u ⟨lu,ua⟩).2
  rcases le_total b u with bu|ub
  · exact (R u ⟨bu,ur⟩).2
  exact sub (by rw [eq]; exact ⟨u,⟨au,ub⟩,rfl⟩)

end
end Tame.Ray.Box.Common

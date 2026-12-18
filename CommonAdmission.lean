module

public import CommonRecord
public import ReflectCone

@[expose] public section

/-!
# Admitting the opposing endpoint prescription

At an active start of either frame arc, arbitrarily near exterior
points on its left yield incoming positive markers. At an active end
the same argument from the right yields negative markers.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {P I : Set Space} {E : PlaneEquation P} {a b : ℝ}
    {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}

def opposing : Heights := ![0,-1,-1,1,1,0]

private theorem start_allowed (hi : SectionInterval K P I)
    (yes : ArmEnd K E.H E.d I false) (ab : a < b)
    (arc : ∀ u ∈ Icc a b, K.curve u ∈ I) :
    let h := fun t => E.H (K.curve t)-E.d
    upAt h a ∨ downAt h a → Allowed (upAt h a) (downAt h a) 1 := by
  intro h active
  refine ⟨fun _ => ?_,fun bad => (one_pos.not_gt bad).elim⟩
  rcases active with pos|neg
  · exact pos
  rw [upAt,mem_closure_iff_frequently]
  rw [downAt,mem_closure_iff_frequently] at neg
  intro no
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨u,hu,lu,ub,au⟩ := (neg.and_eventually ((lt_mem_nhds la).and
    ((gt_mem_nhds ab).and (lt_mem_nhds (by linarith : a-1 < a))))).exists
  have off : K.curve u ∉ I := by
    intro on
    have p := hi.on_plane on
    rw [E.plane] at p
    exact (sub_neg.mp hu).ne p
  have ua : u < a := lt_of_not_ge fun bad => off (arc _ ⟨bad,ub.le⟩)
  obtain ⟨q,uq,qa⟩ := exists_between ua
  obtain ⟨v,hv,mk⟩ := (yes u q a ⟨uq,qa,by linarith⟩ off (arc _ ⟨le_rfl,ab.le⟩)).1
  rw [uIoo_of_lt ua] at hv
  exact sub (show v ∈ Ioo l r from ⟨lu.trans hv.1,hv.2.trans ar⟩) (sub_pos.mpr mk)

private theorem end_allowed (hi : SectionInterval K P I)
    (yes : ArmEnd K (-E.H) (-E.d) I true) (ab : a < b)
    (arc : ∀ u ∈ Icc a b, K.curve u ∈ I) :
    let h := fun t => E.H (K.curve t)-E.d
    upAt h b ∨ downAt h b → Allowed (upAt h b) (downAt h b) (-1) := by
  intro h active
  refine ⟨fun bad => (by norm_num : ¬ (0:ℝ) < -1) bad |>.elim,fun _ => ?_⟩
  rcases active with pos|neg
  all_goals try exact neg
  rw [downAt,mem_closure_iff_frequently]
  rw [upAt,mem_closure_iff_frequently] at pos
  intro no
  obtain ⟨l,r,⟨lb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨u,hu,ur,au,ub⟩ := (pos.and_eventually ((gt_mem_nhds br).and
    ((lt_mem_nhds ab).and (gt_mem_nhds (by linarith : b < b+1))))).exists
  have off : K.curve u ∉ I := by
    intro on
    have p := hi.on_plane on
    rw [E.plane] at p
    exact (sub_pos.mp hu).ne' p
  have bu : b < u := lt_of_not_ge fun bad => off (arc _ ⟨au.le,bad⟩)
  obtain ⟨q,bq,qu⟩ := exists_between bu
  obtain ⟨v,hv,mk⟩ := (yes u q b ⟨bq,qu,ub⟩ off (arc _ ⟨ab.le,le_rfl⟩)).1
  rw [uIoo_of_gt bu] at hv
  exact sub (show v ∈ Ioo l r from ⟨lb.trans hv.1,hv.2.trans ur⟩)
    (sub_neg.mpr (neg_lt_neg_iff.mp mk))

theorem admission (same : A.I = A.J) {F : PlaneEquation A.P}
    (start : ArmEnd K F.H F.d A.I false) (last : ArmEnd K (-F.H) (-F.d) A.I true)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k)))
    {z : (A.test m n k).S} (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    ∀ i, let h := fun t => F.H (K.curve t) - F.d
         let s := (A.test m n k).time z.val i
         upAt h s ∨ downAt h s → Allowed (upAt h s) (downAt h s) (opposing i) := by
  let t := A.clock6 z
  have ord : StrictMono t := ((A.control.marked _).reg.real z.val z.property).fit.order
  have au := ord (by decide : (0 : Fin 6) < 1)
  have wz := ord (by decide : (3 : Fin 6) < 4)
  have front : ∀ s ∈ Icc (t 0) (t 1), K.curve s ∈ A.I := (trim _ hz).1 false
  have rear : ∀ s ∈ Icc (t 3) (t 4), K.curve s ∈ A.I := by
    rw [same]
    exact (trim _ hz).1 true
  intro i
  fin_cases i
  · exact fun _ => allowed_zero _ _
  · exact end_allowed (E := F) A.pin.left last au front
  · exact end_allowed (E := F) A.pin.left last wz rear
  · exact start_allowed (E := F) A.pin.left start wz rear
  · exact start_allowed (E := F) A.pin.left start au front
  exact fun _ => allowed_zero _ _

end
end Tame.Ray.Box.Common

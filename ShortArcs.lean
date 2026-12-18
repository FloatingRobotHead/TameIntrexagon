module

public import SectionLift
public import Tame.LineAndPlane

@[expose] public section

/-!
# Small increases between endpoints in one plane section

An arc leaving the component of its endpoints has its complementary
arc in the plane. Thus it passes through any fixed point of the knot
outside the plane. Compactness gives a uniform positive lower bound
on the increases of all arcs through that point with endpoints in the
plane, even when the measuring line varies.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section

variable {K : Knot} {P : Set Space}

/-- Zero increase forces a positive length arc onto its chord, unless
the arc is a whole period, when the increase is one. -/
private theorem positive_through_point (hp : P ∈ Support.planes K)
    (l : LineParam) {t h s : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (a : K.curve t ∈ P) (b : K.curve (t+h) ∈ P)
    (hs : s ∈ Icc t (t+h)) (off : K.curve s ∉ P) : 0 < increase K l t h := by
  have mono := (lineCoordinate_properties K.continuous (axisLine_closed (K.curve l.1) _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))).2.2.1
  have nn : 0 ≤ increase K l t h := sub_nonneg.mpr (mono (le_add_of_nonneg_right hh.1))
  refine nn.lt_of_ne fun zero => ?_
  have pos : 0 < h := hh.1.lt_of_ne fun e => by
    apply off
    rwa [show s = t by linarith [hs.1,hs.2]]
  have lt : h < 1 := hh.2.lt_of_ne fun e => by
    unfold increase at zero
    rw [e,line_add_one] at zero
    linarith
  have arc := arc_of_zero pos zero.symm
  have ne := knot_distinct K (lt_add_of_pos_right t pos) (by linarith : t+h < t+1)
  have line : axisLine (K.curve t) (K.curve (t+h) - K.curve t) = through K l :=
    chord_line (arc t ⟨le_rfl,by linarith⟩) (arc (t+h) ⟨by linarith,le_rfl⟩) ne
  have mem := arc s hs
  rw [← line] at mem
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
  obtain ⟨H,d,_,_,rfl,_⟩ := hp
  change H (K.curve t) = d at a
  change H (K.curve (t+h)) = d at b
  apply off
  change H (K.curve s) = d
  apply sub_eq_zero.mp
  rw [← a,← map_sub,← hr,map_smul,map_sub,b,a,sub_self,smul_zero]

private theorem avoid_point (hp : P ∈ Support.planes K) {q : ℝ} (off : K.curve q ∉ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : LineParam, ∀ t ∈ Icc (0 : ℝ) 2, ∀ h ∈ Icc (0 : ℝ) 1,
      K.curve t ∈ P → K.curve (t+h) ∈ P → increase K l t h < ε →
      ∀ s ∈ Icc t (t+h), K.curve s ≠ K.curve q := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := LineParam × Icc (0:ℝ) 2 × Time × Icc (0:ℝ) 3
  let t : X → ℝ := fun x => x.2.1.val
  let h : X → ℝ := fun x => x.2.2.1.val
  let s : X → ℝ := fun x => x.2.2.2.val
  have ct : Continuous t := continuous_snd.fst.subtype_val
  have ch : Continuous h := continuous_snd.snd.fst.subtype_val
  have cs : Continuous s := continuous_snd.snd.snd.subtype_val
  let A : Set X := {x | K.curve (t x) ∈ P ∧ K.curve (t x + h x) ∈ P ∧
    s x ∈ Icc (t x) (t x + h x) ∧ K.curve (s x) = K.curve q}
  have cl := listed_closed hp
  have compact : IsCompact A := by
    apply IsClosed.isCompact
    exact (cl.preimage (K.continuous.comp ct)).inter
      ((cl.preimage (K.continuous.comp (ct.add ch))).inter
        (((isClosed_le ct cs).inter (isClosed_le cs (ct.add ch))).inter
          (isClosed_eq (K.continuous.comp cs) continuous_const)))
  let f : X → ℝ := fun x => increase K x.1 (t x) (h x)
  have cf : Continuous f := Split.increase_cont continuous_fst ct ch
  have strict (x) (hx : x ∈ A) : 0 < f x :=
    positive_through_point hp x.1 x.2.2.1.property hx.1 hx.2.1 hx.2.2.1
      (fun e => off (hx.2.2.2 ▸ e))
  obtain ⟨ε,he,low⟩ := compact.exists_forall_le' cf.continuousOn strict
  refine ⟨ε,he,?_⟩
  intro l t' ht h' hh a b small s' hs e
  have bound : s' ∈ Icc (0:ℝ) 3 := ⟨ht.1.trans hs.1,by linarith [ht.2,hh.2,hs.2]⟩
  exact small.not_ge (low (l,⟨t',ht⟩,⟨h',hh⟩,⟨s',bound⟩) ⟨a,b,hs,e⟩)

theorem short_arcs (hp : P ∈ Support.planes K) {u : Space} (hu : u ∈ range K.curve ∩ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : LineParam, ∀ t ∈ Icc (0 : ℝ) 2, ∀ h ∈ Icc (0 : ℝ) 1,
      K.curve t ∈ connectedComponentIn (range K.curve ∩ P) u →
      K.curve (t+h) ∈ connectedComponentIn (range K.curve ∩ P) u →
      increase K l t h < ε →
      ∀ s ∈ Icc t (t+h), K.curve s ∈ connectedComponentIn (range K.curve ∩ P) u := by
  let C := connectedComponentIn (range K.curve ∩ P) u
  have sub : C ⊆ range K.curve ∩ P := connectedComponentIn_subset _ _
  by_cases all : ∀ q, K.curve q ∈ P
  · refine ⟨1,zero_lt_one,?_⟩
    intro l t ht h hh a b small s hs
    have suball : range K.curve ⊆ range K.curve ∩ P := by
      rintro _ ⟨q,rfl⟩
      exact ⟨mem_range_self _,all q⟩
    exact (isPreconnected_range K.continuous).subset_connectedComponentIn
      hu.1 suball (mem_range_self _)
  obtain ⟨q,off⟩ := not_forall.mp all
  obtain ⟨ε,pos,avoid⟩ := avoid_point hp off
  refine ⟨ε,pos,?_⟩
  intro l t ht h hh a b small
  have bp := (sub b).2
  have e := connectedComponentIn_eq a
  rw [e] at b ⊢
  obtain ⟨r,eq,on⟩ := K.section_interval (listed_closed hp) (sub a).2 b
  have upper : t+h ≤ r := by
    by_contra! lt
    have lo : r ≤ t+h-1 := by
      by_contra! gt
      exact knot_distinct K lt (by linarith) eq
    let y := q - (⌊q-t⌋ : ℝ)
    have hy : K.curve y = K.curve q := by
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := q) ⌊q-t⌋
    have yl : t ≤ y := by unfold y; linarith [Int.floor_le (q-t)]
    have yu : y ≤ t+1 := by unfold y; linarith [Int.lt_floor_add_one (q-t)]
    rcases le_total y (t+h) with le|ge
    · exact avoid l t ht h hh (sub a).2 bp small y ⟨yl,le⟩ hy
    have mem : y-1 ∈ uIcc t r := by
      rw [uIcc_of_ge (by linarith [hh.2] : r ≤ t)]
      exact ⟨by linarith,by linarith⟩
    have per : K.curve (y-1) = K.curve q := by
      simpa using (K.periodic (y-1)).symm.trans (by simpa using hy : K.curve (y-1+1) = K.curve q)
    exact off (per ▸ on _ mem)
  have inP : K.curve '' Icc t (t+h) ⊆ range K.curve ∩ P := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨mem_range_self _,on z ?_⟩
    rw [uIcc_of_le ((le_add_of_nonneg_right hh.1).trans upper)]
    exact ⟨hz.1,hz.2.trans upper⟩
  intro s hs
  exact (isPreconnected_Icc.image _ K.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem K.curve (left_mem_Icc.mpr (le_add_of_nonneg_right hh.1)))
    inP (mem_image_of_mem K.curve hs)

end
end Tame.Ray.Box

module

public import Tame.SupportPlanes
public import Tame.ContinuousChange
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! A uniform positive cost for crossing between two fixed components
of a closed convex section of a knot. -/
namespace Tame.Ray.Box
open Set Metric

theorem join_gaps_of_convex {K : Knot} {P : Set Space} (hp : IsClosed P) (cv : Convex ℝ P)
    {u v : Space} (hu : u ∈ range K.curve ∩ P) (hv : v ∈ range K.curve ∩ P)
    (ne : connectedComponentIn (range K.curve ∩ P) u ≠
      connectedComponentIn (range K.curve ∩ P) v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : LineParam, ∀ t ∈ Icc (0 : ℝ) 2, ∀ h ∈ Icc (0 : ℝ) 1,
      K.curve t ∈ connectedComponentIn (range K.curve ∩ P) u →
      K.curve (t+h) ∈ connectedComponentIn (range K.curve ∩ P) v →
      ε ≤ increase K l t h := by
  let A := range K.curve ∩ P
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ((knot_compact K).inter_right hp)
  have closed (z : Space) (hz : z ∈ A) : IsClosed (connectedComponentIn A z) := by
    rw [connectedComponentIn_eq_image hz]
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
  -- Zero increase forces the chord into the knot. Convexity keeps it
  -- in the section, so the endpoints belong to the same component.
  have pos (l : LineParam) (t h : ℝ) (hh : 0 ≤ h)
      (hx : K.curve t ∈ connectedComponentIn A u)
      (hy : K.curve (t+h) ∈ connectedComponentIn A v) : 0 < increase K l t h := by
    have mono : Monotone (lineCoordinate K.curve (through K l)) :=
      (lineCoordinate_properties K.continuous (axisLine_closed _ _)
        (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))).2.2.1
    have le : t ≤ t+h := le_add_of_nonneg_right hh
    have nn : 0 ≤ increase K l t h := sub_nonneg.mpr (mono le)
    apply nn.lt_of_ne
    intro zero
    apply ne
    refine (connectedComponentIn_eq hx).trans (Eq.trans ?_ (connectedComponentIn_eq hy).symm)
    rcases hh.eq_or_lt with e | hpos
    · rw [← e,add_zero]
    have chord : segment ℝ (K.curve t) (K.curve (t+h)) ⊆ A :=
      subset_inter (segment_of_zero hpos zero.symm (right_mem_Icc.mpr le))
        (cv.segment_subset (connectedComponentIn_subset A u hx).2
          (connectedComponentIn_subset A v hy).2)
    have conn : IsPreconnected (segment ℝ (K.curve t) (K.curve (t+h))) :=
      (convex_segment _ _).isPreconnected
    exact connectedComponentIn_eq (conn.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) chord (right_mem_segment ℝ _ _))
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := LineParam × Icc (0 : ℝ) 2 × Time
  let S : Set X := {x | K.curve x.2.1.val ∈ connectedComponentIn A u ∧
    K.curve (x.2.1.val + x.2.2.val) ∈ connectedComponentIn A v}
  have ct : Continuous (fun x : X => x.2.1.val) := continuous_snd.fst.subtype_val
  have ch : Continuous (fun x : X => x.2.2.val) := continuous_snd.snd.subtype_val
  have cs : IsClosed S := ((closed u hu).preimage (K.continuous.comp ct)).inter
    ((closed v hv).preimage (K.continuous.comp (ct.add ch)))
  let f (x : X) := increase K x.1 x.2.1.val x.2.2.val
  have cf : Continuous f := Split.increase_cont continuous_fst ct ch
  by_cases hit : S.Nonempty
  · obtain ⟨x,hx,low⟩ := cs.isCompact.exists_isMinOn hit cf.continuousOn
    refine ⟨f x,pos x.1 x.2.1.val x.2.2.val x.2.2.property.1 hx.1 hx.2,?_⟩
    intro l t ht h hh a b
    let y : X := (l,⟨t,ht⟩,⟨h,hh⟩)
    have hy : y ∈ S := ⟨a,b⟩
    exact (show f x ≤ f y from low hy)
  exact ⟨1,one_pos,fun l t ht h hh a b => (hit ⟨(l,⟨t,ht⟩,⟨h,hh⟩),a,b⟩).elim⟩

theorem join_gaps {K : Knot} {P : Set Space} (hp : P ∈ Support.planes K)
    {u v : Space} (hu : u ∈ range K.curve ∩ P) (hv : v ∈ range K.curve ∩ P)
    (ne : connectedComponentIn (range K.curve ∩ P) u ≠
      connectedComponentIn (range K.curve ∩ P) v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : LineParam, ∀ t ∈ Icc (0 : ℝ) 2, ∀ h ∈ Icc (0 : ℝ) 1,
      K.curve t ∈ connectedComponentIn (range K.curve ∩ P) u →
      K.curve (t+h) ∈ connectedComponentIn (range K.curve ∩ P) v →
      ε ≤ increase K l t h := by
  obtain ⟨H,a,_,_,rfl,_⟩ := hp
  exact join_gaps_of_convex (isClosed_eq H.continuous continuous_const)
    (convex_hyperplane H.toLinearMap.isLinear a) hu hv ne

end Tame.Ray.Box

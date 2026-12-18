module

public import PersistentArc

@[expose] public section

/-!
# Countably many possible fixed positive endpoints

Before choosing any tests, list the candidate endpoints using a listed
plane, a traversal, and two rational parameters. One rational parameter
selects a side of the plane. The other gives a starting time for the
first approach to that side. No choice of an equation for the plane
enters the list.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

private theorem side_test {P : Set Space} (eq : PlaneEquation P) {Z : Space}
    (hz : eq.d < eq.H Z) (X : Space) :
    Disjoint (segment ℝ X Z) P ↔ eq.d < eq.H X := by
  constructor
  · intro miss
    by_contra! low
    obtain ⟨Y,hy,atY⟩ := (convex_segment X Z : Convex ℝ (segment ℝ X Z)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      eq.H.continuous_of_finiteDimensional.continuousOn (show eq.d ∈ Icc (eq.H X) (eq.H Z)
        from ⟨low,hz.le⟩)
    exact disjoint_left.mp miss hy (by rw [eq.plane]; exact atY)
  intro high
  refine disjoint_left.mpr fun Y hy y => ?_
  have gt : eq.d < eq.H Y := (convex_halfSpace_gt eq.H.isLinear eq.d).segment_subset high hz hy
  rw [eq.plane] at y
  exact gt.ne' y

def startAt (K : Knot) (P : Set Space) (r : Bool) (a q : ℚ) : Set ℝ :=
  {u | (a : ℝ) ≤ u ∧ Disjoint (segment ℝ (point K r u) (point K r q)) P}

def endpoints (K : Knot) : Set Space :=
  range (fun i : ↥(Support.planes K) × Bool × ℚ × ℚ =>
    point K i.2.1 (sInf (startAt K i.1.val i.2.1 i.2.2.1 i.2.2.2)))

theorem countable_endpoints (K : Knot) : (endpoints K).Countable := by
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  exact countable_range _

theorem Persistent.mem_endpoints (h : Persistent A E rev x y s t) :
    point K rev t ∈ endpoints K := by
  obtain ⟨a,xa,at'⟩ := exists_rat_btwn (h.interior.1.trans_le h.interior.2.1)
  obtain ⟨v,_,hv⟩ := h.positive.exists
  have cont : Continuous (height K E rev) :=
    (E.H.continuous_of_finiteDimensional.comp (point_cont K rev)).sub continuous_const
  obtain ⟨u,w,⟨uv,vw⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((cont.tendsto v).eventually_const_lt hv)
  obtain ⟨q,uq,qw⟩ := exists_rat_btwn (uv.trans vw)
  have hq : E.d < E.H (point K rev q) := sub_pos.mp (sub ⟨uq,qw⟩)
  let B := startAt K A.P rev a q
  have lower : t ∈ lowerBounds B := by
    rintro w ⟨aw,miss⟩
    by_contra! lt
    have high := (side_test E hq _).mp miss
    exact high.not_ge (sub_nonpos.mp (h.before _ ⟨xa.le.trans aw,lt.le⟩))
  have hits : ∃ᶠ w in 𝓝 t, w ∈ B :=
    h.positive.mono fun w hw => ⟨at'.le.trans hw.1.1.le,
      (side_test E hq _).mpr (sub_pos.mp hw.2)⟩
  have eq : sInf B = t := by
    refine le_antisymm ?_ (le_csInf hits.exists lower)
    by_contra! lt
    obtain ⟨w,hw,low⟩ := (hits.and_eventually (gt_mem_nhds lt)).exists
    exact (csInf_le (show BddBelow B from ⟨t,lower⟩) hw).not_gt low
  exact ⟨(⟨A.P,A.pin.listed⟩,rev,a,q),congrArg (point K rev) eq⟩

end
end Tame.Ray.Box.Mixed

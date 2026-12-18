module

public import Tame.KnotRay
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Correcting one endpoint height

On a short arc bounded by points of nonnegative height, replace h by |h|.
This preserves every zero, even when the zero set accumulates at the endpoint.
The correction is a continuous function of the physical point with a uniform
bound on the whole ambient space.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {h : Space → ℝ} {a b x ε : ℝ}

theorem arc_pair_cover (K : Knot) (ab : a < b) (ba : b < a+1) :
    range K.curve = K.curve '' Icc a b ∪ K.curve '' Icc b (a+1) := by
  rw [← image_union, Icc_union_Icc_eq_Icc ab.le ba.le]
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s,rfl⟩
  let t := s - (⌊s-a⌋ : ℝ)
  have et : K.curve t = K.curve s := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := s) ⌊s-a⌋
  refine ⟨t,⟨?_,?_⟩,et⟩
  · unfold t; linarith [Int.floor_le (s-a)]
  · unfold t; linarith [Int.lt_floor_add_one (s-a)]

theorem reflect_height (ch : Continuous h) (ab : a < b) (ba : b < a+1)
    (ha : 0 ≤ h (K.curve a)) (hb : 0 ≤ h (K.curve b)) (pos : 0 < ε)
    (small : ∀ s ∈ Icc a b, |h (K.curve s)| < ε/2) :
    ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧
      (∀ y ∈ K.curve '' Icc a b, h y + r y = |h y|) ∧
      (∀ y ∈ K.curve '' Icc b (a+1), r y = 0) ∧
      ∀ s, |h (K.curve s) + r (K.curve s)| = |h (K.curve s)| := by
  classical
  let A := K.curve '' Icc a b
  let B := K.curve '' Icc b (a+1)
  have cover : range K.curve = A ∪ B := arc_pair_cover K ab ba
  have overlap (y) (hy : y ∈ A) (gy : y ∈ B) : 0 ≤ h y := by
    obtain ⟨s,⟨sa,sb⟩,rfl⟩ := hy
    obtain ⟨t,⟨bt,ta⟩,eq⟩ := gy
    rcases sa.eq_or_lt with e | l
    · rwa [← e]
    rcases sb.eq_or_lt with e | r
    · rwa [e]
    exact (knot_distinct K (r.trans_le bt) (by linarith) eq.symm).elim
  let f := fun y => if y ∈ A then |h y| - h y else 0
  have onA (y) (hy : y ∈ A) : f y = |h y| - h y := if_pos hy
  have onB (y) (hy : y ∈ B) : f y = 0 := by
    by_cases t : y ∈ A
    · rw [onA y t,abs_of_nonneg (overlap y t hy),sub_self]
    exact if_neg t
  have cf : ContinuousOn f (range K.curve) := by
    rw [cover]
    have cA : ContinuousOn f A := (ch.abs.sub ch).continuousOn.congr onA
    have cB : ContinuousOn f B := continuousOn_const.congr onB
    exact cA.union_of_isClosed cB (isCompact_Icc.image K.continuous).isClosed
      (isCompact_Icc.image K.continuous).isClosed
  let g : C(↥(range K.curve),ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cf⟩
  have bound (q : ↥(range K.curve)) : g q ∈ Ioo (-ε) ε := by
    change f q.val ∈ _
    rcases (show q.val ∈ A ∪ B from cover ▸ q.property) with l | r
    · rw [onA _ l]
      obtain ⟨s,hs,eq⟩ := l
      have low := neg_le_abs (h q.val)
      have inc := le_abs_self (h q.val)
      have tiny := small s hs
      rw [eq] at tiny
      constructor <;> linarith
    rw [onB _ r]
    exact ⟨neg_lt_zero.mpr pos,pos⟩
  obtain ⟨r,br,eq⟩ := g.exists_extension_forall_mem_of_isClosedEmbedding bound
    ⟨0,neg_lt_zero.mpr pos,pos⟩ (knot_compact K).isClosed.isClosedEmbedding_subtypeVal
  have agree (y) (hy : y ∈ range K.curve) : r y = f y := congrFun eq ⟨y,hy⟩
  have left (y) (hy : y ∈ A) : h y + r y = |h y| := by
    rw [agree y (image_subset_range _ _ hy),onA y hy,add_sub_cancel]
  have right (y) (hy : y ∈ B) : r y = 0 := (agree y (image_subset_range _ _ hy)).trans (onB y hy)
  refine ⟨r,r.continuous,fun y => abs_lt.mpr (br y),left,right,?_⟩
  intro s
  rcases (show K.curve s ∈ A ∪ B by rw [← cover]; exact mem_range_self s) with l | t
  · rw [left _ l,abs_abs]
  rw [right _ t,add_zero]

end
end Tame.Ray.Box

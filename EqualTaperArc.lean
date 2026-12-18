module

public import ReflectHeight

@[expose] public section

/-!
# A strict correction on a short arc

On the arc from a positive cut to the zero endpoint, raise the height
to at least the distance to the endpoint, capped by the cut height.
The same construction works in either traversal. Every other point
of the arc then has strictly positive height.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {h : Space → ℝ} {a b x ε : ℝ}

theorem raise_arc (ch : Continuous h) (ab : a < b) (ba : b < a+1)
    (left : x = a ∧ h (K.curve a) = 0 ∧ 0 < h (K.curve b) ∨
      x = b ∧ h (K.curve b) = 0 ∧ 0 < h (K.curve a)) (pos : 0 < ε)
    (small : ∀ s ∈ Icc a b, |h (K.curve s)| < ε/2) :
    ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧
      r (K.curve x) = 0 ∧
      (∀ y ∈ K.curve '' Icc a b, y ≠ K.curve x → 0 < h y + r y) ∧
      (∀ y ∈ K.curve '' Icc b (a+1), r y = 0) := by
  classical
  let A := K.curve '' Icc a b
  let B := K.curve '' Icc b (a+1)
  let c := h (K.curve a) + h (K.curve b)
  have lo : 0 < c := by unfold c; rcases left with ⟨_,e,m⟩|⟨_,e,m⟩ <;> linarith
  have hi : c < ε/2 := by
    have l := (abs_lt.mp (small a (left_mem_Icc.mpr ab.le))).2
    have u := (abs_lt.mp (small b (right_mem_Icc.mpr ab.le))).2
    unfold c
    rcases left with ⟨_,e,m⟩|⟨_,e,m⟩ <;> linarith
  let g (y : Space) := max (h y) (min c (dist y (K.curve x)))
  have cg : Continuous g := by unfold g; fun_prop
  have ea : g (K.curve a) = h (K.curve a) := by
    rcases left with ⟨rfl,eq,_⟩|⟨_,e,_⟩
    · simp [g,eq,lo.le]
    exact max_eq_left ((min_le_left _ _).trans (by unfold c; linarith))
  have eb : g (K.curve b) = h (K.curve b) := by
    rcases left with ⟨_,e,_⟩|⟨rfl,eq,_⟩
    · exact max_eq_left ((min_le_left _ _).trans (by unfold c; linarith))
    simp [g,eq,lo.le]
  have cover : range K.curve = A ∪ B := arc_pair_cover K ab ba
  have overlap (y) (hy : y ∈ A) (gy : y ∈ B) : g y = h y := by
    obtain ⟨s,⟨sa,sb⟩,rfl⟩ := hy
    obtain ⟨t,⟨bt,ta⟩,eq⟩ := gy
    rcases sa.eq_or_lt with e | l
    · rwa [← e]
    rcases sb.eq_or_lt with e | r
    · rwa [e]
    exact (knot_distinct K (r.trans_le bt) (by linarith) eq.symm).elim
  let f := fun y => if y ∈ A then g y - h y else 0
  have onA (y) (hy : y ∈ A) : f y = g y - h y := if_pos hy
  have onB (y) (hy : y ∈ B) : f y = 0 := by
    by_cases t : y ∈ A
    · rw [onA y t,overlap y t hy,sub_self]
    exact if_neg t
  have cf : ContinuousOn f (range K.curve) := by
    rw [cover]
    have cA : ContinuousOn f A := (cg.sub ch).continuousOn.congr onA
    have cB : ContinuousOn f B := continuousOn_const.congr onB
    exact cA.union_of_isClosed cB (isCompact_Icc.image K.continuous).isClosed
      (isCompact_Icc.image K.continuous).isClosed
  let m : C(↥(range K.curve),ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cf⟩
  have bound (q : ↥(range K.curve)) : m q ∈ Ioo (-ε) ε := by
    change f q.val ∈ _
    rcases (show q.val ∈ A ∪ B from cover ▸ q.property) with l | r
    · rw [onA _ l]
      obtain ⟨s,hs,eq⟩ := l
      have tiny := small s hs
      rw [eq,abs_lt] at tiny
      have up : g q.val < ε/2 := max_lt tiny.2 ((min_le_left _ _).trans_lt hi)
      have down : h q.val ≤ g q.val := le_max_left _ _
      constructor <;> linarith
    rw [onB _ r]
    exact ⟨neg_lt_zero.mpr pos,pos⟩
  obtain ⟨r,br,eq⟩ := m.exists_extension_forall_mem_of_isClosedEmbedding bound
    ⟨0,neg_lt_zero.mpr pos,pos⟩ (knot_compact K).isClosed.isClosedEmbedding_subtypeVal
  have agree (y) (hy : y ∈ range K.curve) : r y = f y := congrFun eq ⟨y,hy⟩
  refine ⟨r,r.continuous,fun y => abs_lt.mpr (br y),?_,?_,
    fun y hy => (agree y (image_subset_range _ _ hy)).trans (onB _ hy)⟩
  · rw [agree _ (mem_range_self _)]
    rcases left with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · rw [onA _ (mem_image_of_mem _ (left_mem_Icc.mpr ab.le)),ea,sub_self]
    rw [onA _ (mem_image_of_mem _ (right_mem_Icc.mpr ab.le)),eb,sub_self]
  intro y hy ne
  rw [agree y (image_subset_range _ _ hy),onA _ hy,add_sub_cancel]
  exact lt_of_lt_of_le (lt_min lo (dist_pos.mpr ne)) (le_max_right _ _)

end
end Tame.Ray.Box.Common

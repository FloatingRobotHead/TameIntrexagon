module
public import LocalCrossing

/-!
# Simultaneous shrinking of the two transverse coordinates

A neighborhood of the central circle contains a uniform product
neighborhood by compactness. The same injective affine contraction
of the unit interval works along both axes and fixes the center.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

theorem shrink_tube {O : Set (T × I × I)} (op : IsOpen O)
    (inO : ∀ s, (s,halfLevel,halfLevel) ∈ O) :
    ∃ r : I → I, IsEmbedding r ∧ r halfLevel = halfLevel ∧
      ∀ s u v, (s,r u,r v) ∈ O := by
  have core : (univ : Set T) ×ˢ {(halfLevel,halfLevel)} ⊆ O := by
    rintro ⟨s,p⟩ ⟨_,hp⟩
    change p = (halfLevel,halfLevel) at hp
    subst p
    exact inO s
  obtain ⟨A,B,_,oB,full,center,inc⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton op core
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (oB.mem_nhds (center rfl))
  let c := min ε 1
  have cp : 0 < c := lt_min pos zero_lt_one
  have c1 : c ≤ 1 := min_le_right _ _
  have ce : c ≤ ε := min_le_left _ _
  have bounds (t : I) : -(c/2) ≤ c * (t.val - 1/2) ∧ c * (t.val - 1/2) ≤ c/2 := by
    have low := mul_nonneg cp.le t.property.1
    have high := mul_le_mul_of_nonneg_left t.property.2 cp.le
    constructor <;> linarith
  let r : I → I := fun t => ⟨1/2 + c * (t.val - 1/2),by
    obtain ⟨lo,hi⟩ := bounds t
    constructor <;> linarith⟩
  have cr : Continuous r := (continuous_const.add
    (continuous_const.mul (continuous_subtype_val.sub continuous_const))).subtype_mk _
  have ir : Injective r := by
    intro s t e
    have eq : 1/2 + c * (s.val - 1/2) = 1/2 + c * (t.val - 1/2) := congrArg Subtype.val e
    exact Subtype.ext (sub_left_inj.mp (mul_left_cancel₀ cp.ne' (add_left_cancel eq)))
  have close (t : I) : dist (r t) halfLevel < ε := by
    rw [Subtype.dist_eq,Real.dist_eq]
    change |1/2 + c * (t.val - 1/2) - 1/2| < ε
    obtain ⟨lo,hi⟩ := bounds t
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨r,(cr.isClosedEmbedding ir).isEmbedding,?_,?_⟩
  · apply Subtype.ext
    simp [r,halfLevel]
  intro s u v
  apply inc
  refine ⟨full (mem_univ s),sub ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (close u) (close v)

end
end WeakSakuma
end

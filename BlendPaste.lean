module
public import ClipBlend

/-!
# Continuous clipped displacement over the ordered double segments

On each closed segment the normalized distance from its first endpoint
recovers the segment parameter. The clipped formula gives the same
displacement at a common endpoint from either segment, for every
transverse parameter in the closed interval.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem chord_ratio (a b : E) (ne : a ≠ b) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1-t) • a + t • b - a‖ / ‖b-a‖ = t := by
  have eq : (1-t) • a + t • b - a = t • (b-a) := by module
  rw [eq,norm_smul,Real.norm_of_nonneg ht,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne.symm))]

theorem paste_blend [Fintype J] {Z : Set E} (a b : J → E)
    (cover : Z = ⋃ i, segment ℝ (a i) (b i)) (ne : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) (G : E → E) :
    ∃ L : E × ℝ → E, ContinuousOn L (Z ×ˢ Icc (-1:ℝ) 1) ∧
      (∀ x ∈ Z, L (x,0) = 0) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ r ∈ Icc (-1:ℝ) 1,
        L ((1-t) • a i + t • b i,r) = blend t r (G (a i)) (G (b i)) := by
  classical
  let S (i : J) := segment ℝ (a i) (b i) ×ˢ Icc (-1:ℝ) 1
  let g (i : J) (p : E × ℝ) :=
    blend (‖p.1 - a i‖ / ‖b i - a i‖) p.2 (G (a i)) (G (b i))
  have c (i : J) : Continuous (g i) := by
    unfold g blend cut
    fun_prop
  have endpoint (i j : J) (h : i ≠ j) (p : E × ℝ) (hi : p ∈ S i) (hj : p ∈ S j) :
      g i p = p.2 • G p.1 := by
    rcases p with ⟨x,r⟩
    have hr : r ∈ Icc (-1:ℝ) 1 := hi.2
    rcases meet i j h x hi.1 hj.1 with rfl | rfl
    · have eq : cut 0 r = 0 := by
        rw [cut,neg_zero,max_eq_left (min_le_right _ _)]
      simp [g,blend,eq]
    have eq : cut 1 r = r := by rw [cut,min_eq_left hr.2,max_eq_right hr.1]
    have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne i).symm)
    simp [g,div_self nz,blend,eq]
  let L : E × ℝ → E := fun p => if h : ∃ i, p ∈ S i then g h.choose p else 0
  have agree (i : J) : EqOn L (g i) (S i) := by
    intro p hp
    have h : ∃ i, p ∈ S i := ⟨i,hp⟩
    unfold L
    rw [dif_pos h]
    by_cases e : h.choose = i
    · rw [e]
    exact (endpoint _ _ e p h.choose_spec hp).trans
      (endpoint _ _ (Ne.symm e) p hp h.choose_spec).symm
  have closed (i : J) : IsClosed (S i) := by
    unfold S
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed.prod isClosed_Icc
  have cont (F : Finset J) : ContinuousOn L (⋃ i ∈ F, S i) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((c i).continuousOn.congr (agree i)).union_of_isClosed ih (closed i)
        (isClosed_biUnion_finset fun j _ => closed j)
  have rule (i : J) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
      L ((1-t) • a i + t • b i,r) = blend t r (G (a i)) (G (b i)) := by
    have m : ((1-t) • a i + t • b i,r) ∈ S i :=
      ⟨⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,hr⟩
    rw [agree i m]
    simp only [g,chord_ratio _ _ (ne i) ht.1]
  refine ⟨L,?_,?_,rule⟩
  · apply (cont Finset.univ).mono
    rintro p ⟨hx,hr⟩
    rw [cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi,hr⟩
  · intro x hx
    rw [cover] at hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    rw [segment_eq_image] at h
    obtain ⟨t,ht,rfl⟩ := h
    have hz : cut t 0 = 0 := by
      rw [cut,min_eq_left ht.1,max_eq_right (neg_nonpos.mpr ht.1)]
    rw [rule i t ht 0 (by constructor <;> norm_num)]
    simp [blend,hz]

end
end WeakSakuma.Position
end

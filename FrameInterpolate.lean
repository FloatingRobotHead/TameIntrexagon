module
public import Tangent

/-!
# Linear interpolation on a finite union of segments

The field is prescribed only at the endpoints. On each segment the distances to
its endpoints recover the affine weights. Agreement at common endpoints and
finite closed pasting then give continuity on the whole union.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem endpoint_weight (a b : E) (hne : a ≠ b) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s + t = 1) :
    ‖s • a + t • b - b‖ / ‖a - b‖ = s := by
  have eq : s • a + t • b - b = s • (a - b) := by
    rw [show t = 1 - s by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [eq, norm_smul, Real.norm_of_nonneg hs,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]

theorem interpolate_field [Fintype J] {Z : Set E} (a b : J → E)
    (cover : Z = ⋃ i, segment ℝ (a i) (b i)) (ne : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) (F : E → E) :
    ∃ G : E → E, ContinuousOn G Z ∧
      (∀ i, G (a i) = F (a i) ∧ G (b i) = F (b i)) ∧
      ∀ i (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
        G (s • a i + t • b i) = s • G (a i) + t • G (b i) := by
  classical
  let S (i : J) := segment ℝ (a i) (b i)
  let g (i : J) (x : E) :=
    (‖x - b i‖ / ‖a i - b i‖) • F (a i) + (‖x - a i‖ / ‖b i - a i‖) • F (b i)
  have c (i : J) : Continuous (g i) :=
    (((continuous_id.sub continuous_const).norm.div_const _).smul continuous_const).add
      (((continuous_id.sub continuous_const).norm.div_const _).smul continuous_const)
  have aff (i : J) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
      g i (s • a i + t • b i) = s • F (a i) + t • F (b i) := by
    unfold g
    rw [endpoint_weight _ _ (ne i) s t hs hst, add_comm (s • a i),
      endpoint_weight _ _ (ne i).symm t s ht ((add_comm t s).trans hst)]
  have ha (i : J) : g i (a i) = F (a i) := by
    simpa using aff i 1 0 zero_le_one le_rfl (add_zero 1)
  have hb (i : J) : g i (b i) = F (b i) := by
    simpa using aff i 0 1 le_rfl zero_le_one (zero_add 1)
  have endpoint (i j : J) (h : i ≠ j) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      g i x = F x := by
    rcases meet i j h x hi hj with rfl | rfl
    · exact ha i
    · exact hb i
  let G : E → E := fun x => if h : ∃ i, x ∈ S i then g h.choose x else F x
  have agree (i : J) : EqOn G (g i) (S i) := by
    intro x hx
    have h : ∃ i, x ∈ S i := ⟨i,hx⟩
    unfold G
    rw [dif_pos h]
    by_cases e : h.choose = i
    · rw [e]
    exact (endpoint _ _ e x h.choose_spec hx).trans (endpoint _ _ (Ne.symm e) x hx h.choose_spec).symm
  have closed (i : J) : IsClosed (S i) := by
    unfold S
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have cont (L : Finset J) : ContinuousOn G (⋃ i ∈ L, S i) := by
    induction L using Finset.induction_on with
    | empty => simp
    | @insert i L _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((c i).continuousOn.congr (agree i)).union_of_isClosed ih (closed i)
        (isClosed_biUnion_finset fun j _ => closed j)
  have ea (i : J) : G (a i) = F (a i) :=
    (agree i (left_mem_segment ℝ _ _)).trans (ha i)
  have eb (i : J) : G (b i) = F (b i) :=
    (agree i (right_mem_segment ℝ _ _)).trans (hb i)
  refine ⟨G, ?_, fun i => ⟨ea i, eb i⟩, ?_⟩
  · simpa [S, cover] using cont Finset.univ
  · intro i s t hs ht hst
    rw [ea, eb]
    exact (agree i ⟨s, t, hs, ht, hst, rfl⟩).trans (aff i s t hs ht hst)

end
end WeakSakuma.Position
end

module

public import AllTransfer
public import RearDefs

@[expose] public section

/-!
# Shrinking one physical gap with the other level fixed

On a prescribed positive rear level, a vanishing first increase would put
the entire first arc on the rear line. The chosen rear data exclude that
case. To make the exclusion uniform over all widths, represent any
counterexample with a large first gap in one fixed compact box.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

theorem GoodRear.first_ne_zero {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x : FrameBase τ} (good : GoodRear K hw hs x) : growth K hw hs x false ≠ 0 := by
  intro zero
  have pos : 0 < gap w x false := hw.trans_le (gap_mem hs x false).1
  have arc := arc_of_zero (K := K) (l := wz K hw hs x) (t := start x false) pos zero
  have lt := lt_add_of_pos_right (start x false) pos
  refine good ?_ (rational_of_arc K _ lt arc)
  intro j
  fin_cases j
  · exact arc _ (left_mem_Icc.mpr lt.le)
  · exact arc _ (right_mem_Icc.mpr lt.le)
  · rw [wz_line]
    change K.curve (start x true) - K.curve (start x true) ∈ Submodule.span ℝ {chord K w x}
    rw [sub_self]
    exact Submodule.zero_mem _
  rw [wz_line]
  change chord K w x ∈ Submodule.span ℝ {chord K w x}
  exact Submodule.subset_span (mem_singleton _)

theorem first_gap_small (K : Knot) {τ H : ℝ} (ht : 0 < τ) (hH : H < 3/4)
    {W : ℕ → ℝ} {C : ℕ → Bool → FrameBase τ → ℝ}
    (hw : ∀ k, 0 < W k) (hs : ∀ k, W k < 1/2)
    (small : ∀ r : ℝ, 0 < r → ∃ k, W k ≤ r)
    (cc : ∀ k i, Continuous (C k i))
    (bc : ∀ k i x, C k i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y)
    {t : ℝ} (pos : 0 < t) (le : t ≤ H)
    (good : ∀ a x, growth K (hw a) (hs a) x true * C a true x = t →
      GoodRear K (hw a) (hs a) x) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a x,
      growth K (hw a) (hs a) x true * C a true x = t →
      growth K (hw a) (hs a) x false * C a false x ∈ Ioo 0 δ → gap (W a) x false < ε := by
  intro ε he
  obtain ⟨d,hd,_,faces⟩ := gap_faces K pos hH
  obtain ⟨k,hk⟩ := small (min d ε) (lt_min hd he)
  obtain ⟨kd,ke⟩ := le_min_iff.mp hk
  let F (a : ℕ) (i : Bool) (x : FrameBase τ) := growth K (hw a) (hs a) x i * C a i x
  have cf (a i) : Continuous (F a i) :=
    (growth_continuous K (hw a) (hs a) i).mul (cc a i)
  let A := {y | F k true y = t}
  have ca : IsCompact A := (isClosed_eq (cf k true) continuous_const).isCompact
  have zero : (0 : ℝ) ∉ F k false '' A := by
    rintro ⟨y,hy,e⟩
    exact (mul_ne_zero (good k y hy).first_ne_zero
      (show 0 < C k false y by linarith [(bc k false y).1]).ne') e
  obtain ⟨δ,hδ,avoid⟩ := Metric.isOpen_iff.mp
    (ca.image (cf k false)).isClosed.isOpen_compl 0 zero
  refine ⟨min δ H,lt_min hδ (pos.trans_le le),?_⟩
  intro a x rear front
  by_contra! large
  have sign (i) : (gap (W a) x i ≤ d → F a i x < t) ∧
      (1-d ≤ gap (W a) x i → H < F a i x) := by
    have g := gap_mem (hs a) x i
    exact faces (wz K (hw a) (hs a) x) _ (start_mem ht x i) _
      ⟨(hw a).le.trans g.1, g.2.trans (sub_le_self _ (hw a).le)⟩ _ (bc a i x)
  have fits (i) : gap (W a) x i ∈ Icc (W k) (1-W k) := by
    have high : F a i x ≤ H := by
      cases i
      · exact (front.2.trans_le (min_le_right _ _)).le
      exact rear.le.trans le
    refine ⟨?_,(lt_of_not_ge (fun h => (sign i).2 h |>.not_ge high)).le.trans
      (sub_le_sub_left kd 1)⟩
    cases i
    · exact ke.trans large
    exact kd.trans (lt_of_not_ge (fun h => ((sign true).1 h).ne rear)).le
  let y := retrim (hs k) (W a) x
  have same (i) : F k i y = F a i x :=
    congrArg₂ (· * ·) (retrim_growth K (hw k) (hs k) (hw a) (hs a) fits i)
      (compat k a y x rfl (retrim_gap (hs k) fits) i)
  have near : F a false x ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos front.1]
    exact front.2.trans_le (min_le_left _ _)
  exact avoid near ⟨y,(same true).trans rear,same false⟩

end
end Tame.Ray.Box

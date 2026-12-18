module

public import EndTimes

@[expose] public section

/-!
# Positive lower bounds from active endpoints

The two lifted times lie between zero and three. Only finitely many
ordered pairs occur there in a fixed active section. For W and Z those
two times also determine the line used for the growth measurement.
-/

namespace Tame.Ray.Box
open Set
variable {K : Knot} {P I : Set Space}

private theorem endpoint_lower (hp : P ∈ Support.planes K) (hi : SectionInterval K P I)
    (f : ℝ × ℝ → ℝ) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ w : ℝ} (_ht : 0 < τ) (_hw : 0 < w) (_hs : w < 1/2)
      (x : FrameBase τ), K.curve (start x i) ∈ I ∩ K.activeImage P →
      K.curve (start x i + gap w x i) ∈ I ∩ K.activeImage P →
      0 < f (start x i,start x i + gap w x i) → ε ≤ f (start x i,start x i + gap w x i) := by
  let A := {t : ℝ | t ∈ Icc (0:ℝ) 3 ∧ K.curve t ∈ I ∩ K.activeImage P}
  have ha : A.Finite := section_times_finite hp hi
  let B := (A ×ˢ A) ∩ {q | 0 < f q}
  have hb : B.Finite := (ha.prod ha).subset inter_subset_left
  have lower : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ B, ε ≤ f q := by
    by_cases ne : B.Nonempty
    · obtain ⟨q,hq,least⟩ := B.exists_min_image f hb ne
      exact ⟨f q,hq.2,least⟩
    exact ⟨1,one_pos,fun q hq => (ne ⟨q,hq⟩).elim⟩
  obtain ⟨ε,he,low⟩ := lower
  refine ⟨ε,he,?_⟩
  intro τ w ht hw hs x a b pos
  obtain ⟨a₀,a₂⟩ := start_mem ht x i
  obtain ⟨g₀,g₁⟩ := gap_mem hs x i
  exact low _ ⟨⟨⟨⟨a₀,by linarith⟩,a⟩,⟨⟨by linarith,by linarith⟩,b⟩⟩,pos⟩

theorem endpoint_gap_lower (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ w : ℝ} (_ht : 0 < τ) (_hw : 0 < w) (_hs : w < 1/2)
      (x : FrameBase τ), vertices K w x 0 ∈ I ∩ K.activeImage P →
      vertices K w x 1 ∈ I ∩ K.activeImage P → ε ≤ gap w x false := by
  obtain ⟨ε,he,low⟩ := endpoint_lower hp hi (fun q => q.2 - q.1) false
  refine ⟨ε,he,?_⟩
  intro τ w ht hw hs x a b
  have h := low ht hw hs x a b
  simpa only [add_sub_cancel_left] using
    h (sub_pos.mpr (lt_add_of_pos_right _ (hw.trans_le (gap_mem hs x false).1)))

theorem endpoint_growth_lower (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ w : ℝ} (_ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
      (x : FrameBase τ), vertices K w x 2 ∈ I ∩ K.activeImage P →
      vertices K w x 3 ∈ I ∩ K.activeImage P →
      0 < growth K hw hs x true → ε ≤ growth K hw hs x true := by
  let f (q : ℝ × ℝ) :=
    let l := axisLine (K.curve q.1) (K.curve q.2 - K.curve q.1)
    lineCoordinate K.curve l q.2 - lineCoordinate K.curve l q.1
  obtain ⟨ε,he,low⟩ := endpoint_lower hp hi f true
  refine ⟨ε,he,?_⟩
  intro τ w ht hw hs x a b
  unfold growth increase
  rw [wz_line]
  exact low ht hw hs x a b

end Tame.Ray.Box

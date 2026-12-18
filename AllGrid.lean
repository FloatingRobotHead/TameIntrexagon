module

public import GridChoice
public import AllCuts

@[expose] public section

/-! Prescribe countably many level pairs once, with the same weights
whenever two box widths represent the same physical frame. On each
box the collinear exceptions along grid edges have a countable cover
by compact totally disconnected sets of actual vertices. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

set_option maxHeartbeats 1400000 in
theorem choose_all_grid_weights (K : Knot) {τ : ℝ} (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (bad : ¬ OpenPairs K) (T : ℕ → Bool → ℝ) (pos : ∀ n i, 0 < T n i)
    (R : ℕ → Set (Set Rear.Data)) (rc : ∀ a, (R a).Countable)
    (rt : ∀ a, ∀ A ∈ R a, IsCompact A ∧ IsTotallyDisconnected A) :
    ∃ C : ℕ → Bool → FrameBase τ → ℝ, (∀ a i, Continuous (C a i)) ∧
      (∀ a i d u, C a i (topEdge d,u) = C a i (bottom d,u)) ∧
      (∀ a i x, C a i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a n x, (∀ i, growth K (hw a) (hs a) x i * C a i x = T n i) →
        Selected K (hw a) (hs a) x) ∧
      (∀ a n i x, growth K (hw a) (hs a) x i * C a i x = T n i →
        Rear.key K (hw a) (hs a) x ∉ ⋃₀ (R a)) ∧
      (∀ a, GridControl K (hw a) (hs a) T (C a)) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y) ∧
      ∀ n i a, ∀ U ∈ R a, Disjoint (Rear.PhysicalSlice K hw hs (fun b => C b i) i (T n i))
        (Rear.physicalKey (W a) '' U) := by
  choose A ca sa sel using fun a => selection_pieces (τ := τ) K (hw a) (hs a) bad
  choose B cb sb cov using fun a => all_collinear_pieces (τ := τ) K (hw a) (hs a) bad
  choose E ce se act using fun a => Rear.two_active_distinct_cover K (hw a) (hs a) ht
  let S (a : ℕ) := A a ∪ B a
  let F (a : ℕ) := E a ∪ R a
  have cs (a) : (S a).Countable := (ca a).union (cb a)
  have cf (a) : (F a).Countable := (ce a).union (rc a)
  have small (a) : ∀ U ∈ S a, IsCompact U ∧ RearCuttable K (hw a) (hs a) U :=
    fun U h => h.elim (sa a U) (sb a U)
  have extra (a) : ∀ U ∈ F a, IsCompact U ∧ IsTotallyDisconnected U :=
    fun U h => h.elim (se a U) (rt a U)
  obtain ⟨C,cc,sc,bc,off,single,slices,same,disj⟩ :=
    avoid_all_slices K ht W hw hs (L := T) pos S cs small F cf extra
  refine ⟨C,cc,sc,bc,?_,?_,?_,same,fun n i a U hu => disj n i a U (Or.inr hu)⟩
  · intro a n x eq
    exact sel a x (off a n x eq).1 (fun U hu => (off a n x eq).2 U (Or.inl hu))
  · intro a n i x eq h
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp h
    exact (single a n i x eq).2 U (Or.inr hu) hx
  intro a
  letI : Countable (S a) := (cs a).to_subtype
  let J := ℕ × Bool × S a
  let pieces (j : J) := j.2.2.val ∩
    {x | growth K (hw a) (hs a) x j.2.1 * C a j.2.1 x = T j.1 j.2.1}
  have thin (j : J) : IsCompact (pieces j) ∧ IsTotallyDisconnected (pieces j) := by
    refine ⟨(small a _ j.2.2.property).1.inter_right ?_,
      slices a j.1 j.2.1 _ j.2.2.property⟩
    exact isClosed_eq ((growth_continuous K (hw a) (hs a) j.2.1).mul (cc a _)) continuous_const
  obtain ⟨D,cd,sd,inc⟩ := Rear.vertices_thin_cover K ht (hw a) (hs a) pieces thin
  refine ⟨D,cd,sd,?_⟩
  intro n i x eq
  obtain ⟨g,miss⟩ := single a n i x eq
  refine ⟨g,?_⟩
  intro comp line
  constructor
  · intro P hp j k ne hj hk
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp
      (act a x line P hp j k (comp.completed.distinct.ne ne) hj hk)
    exact miss U (Or.inl hu) hx
  intro uncovered
  have notFlat : ¬ FlatFrame K (W a) x := by
    intro flat
    obtain ⟨P,hp,hc⟩ := flat_listed g line flat
    exact uncovered (covered_iff.mpr ⟨P,hp,hc⟩)
  have free : ∀ u v : ℝ, u < v → ∃ t ∈ Icc u v,
      K.curve t ∉ through K (wz K (hw a) (hs a) x) := by
    intro u v uv
    by_contra! h
    exact g line (rational_of_arc K _ uv h)
  obtain ⟨U,hu,hx⟩ := mem_sUnion.mp (cov a x comp
    (fun j => active_of_thin K (axisLine_closed _ _) free (vertices_mem K (W a) x j) (line j)) notFlat)
  exact inc (n,i,⟨U,Or.inr hu⟩) x ⟨hx,eq⟩

end
end Tame.Ray.Box

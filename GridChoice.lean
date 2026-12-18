module

public import GridFrames
public import SingleCuts
public import VertexHalf
public import TwoActive

@[expose] public section

/-! One pair of weight functions serves every grid path, with full
selection at its marked levels and one-coordinate avoidance along its edges. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def GridControl (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (T : ℕ → Bool → ℝ) (C : Bool → FrameBase τ → ℝ) : Prop :=
  ∃ D : Set (Set FourPoints), D.Countable ∧
    (∀ A ∈ D, IsCompact A ∧ IsTotallyDisconnected A) ∧
    ∀ n i x, growth K hw hs x i * C i x = T n i →
      GoodRear K hw hs x ∧
      (CompletedForward K hw hs x → CollinearFrame K hw hs x →
        AtMostOne K (vertices K w x) ∧
        (vertices K w x ∉ Covered K → vertices K w x ∈ ⋃₀ D))

/- The weights can simultaneously avoid any extra countable family
of compact totally disconnected sets in the space of rear data. -/
set_option maxHeartbeats 1400000 in
theorem choose_grid_weights (K : Knot) (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (bad : ¬ OpenPairs K) (T : ℕ → Bool → ℝ) (pos : ∀ n i, 0 < T n i)
    {R : Set (Set Rear.Data)} (rc : R.Countable)
    (rt : ∀ A ∈ R, IsCompact A ∧ IsTotallyDisconnected A) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ n x, (∀ i, growth K hw hs x i * C i x = T n i) → Selected K hw hs x) ∧
      (∀ n i x, growth K hw hs x i * C i x = T n i → Rear.key K hw hs x ∉ ⋃₀ R) ∧
      GridControl K hw hs T C := by
  obtain ⟨A,ca,sa,sel⟩ := selection_pieces (τ := τ) K hw hs bad
  obtain ⟨B,cb,sb,cov⟩ := all_collinear_pieces (τ := τ) K hw hs bad
  obtain ⟨E,ce,se,act⟩ := Rear.two_active_distinct_cover K hw hs ht
  let S := A ∪ B
  let F := E ∪ R
  letI : Countable S := (ca.union cb).to_subtype
  letI : Countable F := (ce.union rc).to_subtype
  have small (j : S) : IsCompact j.val ∧ RearCuttable K hw hs j.val :=
    j.property.elim (sa _) (sb _)
  have extra (j : F) : IsCompact j.val ∧ IsTotallyDisconnected j.val :=
    j.property.elim (se _) (rt _)
  obtain ⟨C,cc,sc,bc,off,single,slices⟩ := avoid_pair_slices K ht hw hs (L := T)
    pos (fun j : S => j.val) small (fun j : F => j.val) extra
  refine ⟨C,cc,sc,bc,?_,?_,?_⟩
  · intro n x eq
    exact sel x (off n x eq).1 (fun U hu => (off n x eq).2 ⟨U,Or.inl hu⟩)
  · intro n i x eq h
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp h
    exact (single n i x eq).2 ⟨U,Or.inr hu⟩ hx
  let J := ℕ × Bool × S
  let pieces (j : J) := j.2.2.val ∩
    {x | growth K hw hs x j.2.1 * C j.2.1 x = T j.1 j.2.1}
  have thin (j : J) : IsCompact (pieces j) ∧ IsTotallyDisconnected (pieces j) := by
    refine ⟨(small j.2.2).1.inter_right ?_,slices j.1 j.2.1 j.2.2⟩
    exact isClosed_eq ((growth_continuous K hw hs j.2.1).mul (cc _)) continuous_const
  obtain ⟨D,cd,sd,inc⟩ := Rear.vertices_thin_cover K ht hw hs pieces thin
  refine ⟨D,cd,sd,?_⟩
  intro n i x eq
  obtain ⟨g,miss⟩ := single n i x eq
  refine ⟨g,?_⟩
  intro comp line
  constructor
  · intro P hp j k ne hj hk
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp
      (act x line P hp j k (comp.completed.distinct.ne ne) hj hk)
    exact miss ⟨U,Or.inl hu⟩ hx
  intro uncovered
  have notFlat : ¬ FlatFrame K w x := by
    intro flat
    obtain ⟨P,p,a⟩ := flat_listed g line flat
    exact uncovered (covered_iff.mpr ⟨P,p,a⟩)
  have free : ∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ through K (wz K hw hs x) := by
    intro a b ab
    by_contra! h
    exact g line (rational_of_arc K _ ab h)
  obtain ⟨U,hu,hx⟩ := mem_sUnion.mp (cov x comp
    (fun j => active_of_thin K (axisLine_closed _ _) free (vertices_mem K w x j) (line j)) notFlat)
  exact inc (n,i,⟨U,Or.inr hu⟩) x ⟨hx,eq⟩

end
end Tame.Ray.Box

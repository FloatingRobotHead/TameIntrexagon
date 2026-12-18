module

public import Tame.Glue
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! A path of admissible levels through any finite list of targets. -/
namespace Tame.Ray.Box
open Set

theorem box_path {lo hi : ℝ} (le : lo ≤ hi) (S : Set (Bool → ℝ)) (fin : S.Finite)
    (h : ∀ l ∈ S, ∀ i, l i ∈ Icc lo hi) :
    ∃ L : Time → Bool → ℝ, Continuous L ∧ (∀ t i, L t i ∈ Icc lo hi) ∧ S ⊆ range L := by
  let B := {l : Bool → ℝ | ∀ i, l i ∈ Icc lo hi}
  have cv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab i
    exact convex_Icc lo hi (hx i) (hy i) ha hb hab
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨fun _ _ => lo, continuous_const, fun _ _ => ⟨le_rfl, le⟩, empty_subset _⟩
  | @insert y S _ _ ih =>
    obtain ⟨f,cf,bf,sf⟩ := ih (fun x hx => h x (mem_insert_of_mem _ hx))
    let p : Path (f 0) (f 1) := ⟨⟨f,cf⟩,rfl,rfl⟩
    let q := Path.segment (f 1) y
    refine ⟨p.trans q,(p.trans q).continuous,?_,?_⟩
    · change ∀ t, (p.trans q) t ∈ B
      rw [← range_subset_iff, Path.trans_range]
      refine union_subset (range_subset_iff.mpr bf) ?_
      rw [Path.range_segment]
      exact cv.segment_subset (bf 1) (h y (mem_insert _ _))
    · rw [Path.trans_range]
      exact insert_subset_iff.mpr ⟨Or.inr ⟨1,q.target⟩,sf.trans subset_union_left⟩

end Tame.Ray.Box

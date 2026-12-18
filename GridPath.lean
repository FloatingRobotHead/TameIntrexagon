module

public import Tame.Statement
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! A path visiting finitely many level pairs along grid lines. -/
namespace Tame.Ray.Box
open Set

/-- Visit a finite list, always keeping one coordinate equal to a listed
coordinate. Each excursion goes from the base point to its target and back. -/
theorem grid_path {lo H : ℝ} (T : ℕ → (Bool → ℝ)) (hT : ∀ n i, T n i ∈ Icc lo H)
    (s : Finset ℕ) :
    ∃ G : Time → Bool → ℝ, Continuous G ∧ (∀ u i, G u i ∈ Icc lo H) ∧
      T 0 ∈ range G ∧ (∀ n ∈ s, T n ∈ range G) ∧ ∀ u, ∃ n i, G u i = T n i := by
  let Q : Set (Bool → ℝ) := {x | (∀ i, x i ∈ Icc lo H) ∧ ∃ n i, x i = T n i}
  have straight {x y : (Bool → ℝ)} (hx : ∀ i, x i ∈ Icc lo H) (hy : ∀ i, y i ∈ Icc lo H)
      (n : ℕ) (i : Bool) (ex : x i = T n i) (ey : y i = T n i) :
      range (Path.segment x y) ⊆ Q := by
    rw [Path.range_segment]
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨fun j => convex_Icc lo H (hx j) (hy j) ha hb hab,n,i,?_⟩
    change a * x i + b * y i = T n i
    rw [ex,ey,← add_mul,hab,one_mul]
  have reach (n : ℕ) : ∃ q : Path (T 0) (T n), range q ⊆ Q := by
    let c : (Bool → ℝ) := fun i => if i then T n true else T 0 false
    have hc : ∀ i, c i ∈ Icc lo H := by
      intro i
      cases i
      · exact hT 0 false
      · exact hT n true
    refine ⟨(Path.segment (T 0) c).trans (Path.segment c (T n)),?_⟩
    rw [Path.trans_range]
    exact union_subset (straight (hT 0) hc 0 false rfl rfl)
      (straight hc (hT n) n true rfl rfl)
  have loop : ∃ p : Path (T 0) (T 0), range p ⊆ Q ∧ ∀ n ∈ s, T n ∈ range p := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Path.refl (T 0),?_,by simp⟩
      rw [Path.refl_range]
      exact singleton_subset_iff.mpr ⟨hT 0,0,false,rfl⟩
    | @insert a s _ ih =>
      obtain ⟨p,hp,visit⟩ := ih
      obtain ⟨q,hq⟩ := reach a
      refine ⟨p.trans (q.trans q.symm),?_⟩
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      refine ⟨union_subset hp (union_subset hq hq),?_⟩
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact Or.inr (Or.inl q.target_mem_range)
      · exact Or.inl (visit n hn)
  obtain ⟨p,hp,visit⟩ := loop
  exact ⟨p,p.continuous,fun u => (hp (mem_range_self u)).1,p.source_mem_range,
    visit,fun u => (hp (mem_range_self u)).2⟩

end Tame.Ray.Box

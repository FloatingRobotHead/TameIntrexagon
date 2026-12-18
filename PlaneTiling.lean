module

public import PlaneHull
public import PlaneCell
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-!
# Filling preserves closed grid cells

Off the old boundary each newly added point lies in a tile whose
interior is connected and disjoint from the old tiles. Hence the entire
tile belongs to the filled set, including its boundary by closure.
-/
namespace Tame.PlaneHull
open Set
local notation "P" => ℝ × ℝ

variable {T : Set P} {q : P}

/-- A tile disjoint from T in its interior is either contained in the
fill or has no new point in the fill. -/
theorem tile_subset_fill (cl : IsClosed T) {V : Set P}
    (cv : IsPreconnected (interior V)) (dense : closure (interior V) = V)
    (off : Disjoint (interior V) T) {x : P} (hx : x ∈ V)
    (inF : x ∈ fill T q) (out : x ∉ T) : V ⊆ fill T q := by
  let U := pathComponentIn Tᶜ q
  have bd : closure U ∩ Tᶜ ⊆ U := by
    intro y hy
    by_contra no
    have fr : y ∈ frontier U := ⟨hy.1,fun m => no (interior_subset m)⟩
    exact (frontier_reached cl.isOpen_compl q fr) hy.2
  have h : interior V ⊆ fill T q := by
    intro y hy u
    have sub : interior V ⊆ U :=
      cv.subset_of_closure_inter_subset (cl.isOpen_compl.pathComponentIn q)
        ⟨y,hy,u⟩ (fun _ h => bd ⟨h.1,disjoint_left.mp off h.2⟩)
    exact inF (bd ⟨closure_mono sub (dense.symm ▸ hx),out⟩)
  exact dense ▸ closure_minimal h (fill_closed cl q)

variable {r : ℝ}

theorem cell_compact (r : ℝ) (i : ℤ × ℤ) : IsCompact (cell r i) :=
  isCompact_Icc.prod isCompact_Icc

theorem cell_interior (r : ℝ) (i : ℤ × ℤ) :
    interior (cell r i) = Ioo (r*i.1) (r*i.1+r) ×ˢ Ioo (r*i.2) (r*i.2+r) := by
  rw [cell,interior_prod_eq,interior_Icc,interior_Icc]

theorem center_mem (p : 0 < r) (i : ℤ × ℤ) : center r i ∈ interior (cell r i) := by
  rw [cell_interior]
  simp only [center,Set.mem_prod,Set.mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cell_dense (p : 0 < r) (i : ℤ × ℤ) :
    closure (interior (cell r i)) = cell r i := by
  rw [cell_interior,closure_prod_eq,closure_Ioo (by linarith),closure_Ioo (by linarith),cell]

theorem cell_inside_connected (r : ℝ) (i : ℤ × ℤ) :
    IsPreconnected (interior (cell r i)) := by
  rw [cell_interior]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

private theorem index_eq (p : 0 < r) {a b : ℤ} {x : ℝ}
    (u : x ∈ Ioo (r*a) (r*a+r)) (v : x ∈ Icc (r*b) (r*b+r)) : a = b := by
  rcases lt_trichotomy a b with l|e|l
  · have h : (a:ℝ) + 1 ≤ b := by exact_mod_cast (Int.add_one_le_of_lt l)
    linarith [mul_le_mul_of_nonneg_left h p.le,u.2,v.1]
  · exact e
  have h : (b:ℝ) + 1 ≤ a := by exact_mod_cast (Int.add_one_le_of_lt l)
  linarith [mul_le_mul_of_nonneg_left h p.le,u.1,v.2]

theorem cell_unique (p : 0 < r) {i j : ℤ × ℤ} {x : P}
    (u : x ∈ interior (cell r i)) (v : x ∈ cell r j) : i = j := by
  rw [cell_interior] at u
  exact Prod.ext (index_eq p u.1 v.1) (index_eq p u.2 v.2)

theorem cell_cover (p : 0 < r) (x : P) : ∃ i, x ∈ cell r i := by
  have mem (y : ℝ) : y ∈ Icc (r*⌊y/r⌋) (r*⌊y/r⌋+r) := by
    constructor
    · rw [mul_comm]
      exact (le_div_iff₀ p).mp (Int.floor_le _)
    have h := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (y/r))
    linarith
  exact ⟨(⌊x.1/r⌋,⌊x.2/r⌋),mem _,mem _⟩

theorem fill_cell_union (p : 0 < r) (cl : IsClosed T) (q : P)
    (cover : ∀ x ∈ T, ∃ i, x ∈ cell r i ∧ cell r i ⊆ T) :
    fill T q = ⋃ i ∈ {j | center r j ∈ fill T q}, cell r i := by
  have far {i} (off : ¬cell r i ⊆ T) : Disjoint (interior (cell r i)) T := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨j,hj,jt⟩ := cover y h
    exact off ((cell_unique p hy hj).symm ▸ jt)
  have all (i) (x) (hx : x ∈ cell r i) (f : x ∈ fill T q)
      (out : x ∉ T) : cell r i ⊆ fill T q :=
    tile_subset_fill cl (cell_inside_connected r i) (cell_dense p i)
      (far (fun h => out (h hx))) hx f out
  apply Subset.antisymm
  · intro x hx
    by_cases h : x ∈ T
    · obtain ⟨i,hi,s⟩ := cover x h
      exact mem_iUnion₂.mpr ⟨i,subset_fill T q (s (interior_subset (center_mem p i))),hi⟩
    obtain ⟨i,hi⟩ := cell_cover p x
    exact mem_iUnion₂.mpr ⟨i,all i x hi hx h (interior_subset (center_mem p i)),hi⟩
  refine iUnion₂_subset fun i h => ?_
  by_cases s : cell r i ⊆ T
  · exact s.trans (subset_fill _ _)
  exact all i _ (interior_subset (center_mem p i)) h (disjoint_left.mp (far s) (center_mem p i))

end Tame.PlaneHull

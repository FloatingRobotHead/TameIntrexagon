module

public import DirectHull

@[expose] public section

namespace Tame.Hull
open Set

/-- The polygon itself, traversed in six equal time intervals. -/
theorem polygon_second_hull {v : Fin 6 → Space} (tr : TrefoilHexagon v) :
    ∃ K : Knot, range K.curve = range (polygonMap v) ∧
      (∀ i : Fin 6, ∀ s ∈ Icc (0:ℝ) 1,
        K.curve (((i.val:ℝ)+s)/6) = edge (v i) (v (i+1)) s) ∧
      ∃ P Q : Space, Witness v P Q ∧ ∀ u ∈ Icc (0:ℝ) 1, edge P Q u ∈ secondHull K := by
  obtain ⟨K,im,read⟩ := polygon_knot (n:=3) v tr.1
  have read' (i : Fin 6) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      K.curve (((i.val:ℝ)+s)/6) = edge (v i) (v (i+1)) s := by
    simpa only [show ((↑(3:ℕ):ℝ)+3) = 6 by norm_num] using read i s hs
  obtain ⟨P,Q,w⟩ := Direct.arbitrary_hexagon tr
  refine ⟨K,im,read',P,Q,w,?_⟩
  let t : Fin 6 → ℝ := fun i => (i.val:ℝ)/6
  have ord : StrictMono t := by
    intro i j h
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (show i.val < j.val from h)) (by norm_num)
  have width : t 5 < t 0 + 1 := by norm_num [t]
  have eq : K.curve ∘ t = v := by
    funext i
    simpa only [Function.comp_apply,t,add_zero,edge_zero] using read' i 0 ⟨le_rfl,zero_le_one⟩
  exact segment_transfer ord width (by rw [eq]; exact w)
#print axioms polygon_second_hull
end Tame.Hull

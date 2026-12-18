module

public import EqualTaperCuts

@[expose] public section

/-! Open physical neighborhoods bounded on the knot by just two cuts. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Metric
noncomputable section
variable {K : Knot} {l r : ℝ}

theorem taper_window (K : Knot) (lr : l < r) (rl : r < l+1) :
    ∃ V : Set Space, IsOpen V ∧ K.curve '' Ioo l r ⊆ V ∧
      (∀ y ∈ V, y ∈ range K.curve → y ∈ K.curve '' Ioo l r) ∧
      (∀ y ∈ range K.curve, y ∉ V → y ∈ K.curve '' Icc r (l+1)) ∧
      (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y = K.curve l ∨ y = K.curve r) := by
  let A := K.curve '' Icc l r
  let B := K.curve '' Icc r (l+1)
  have ca : IsClosed A := (isCompact_Icc.image K.continuous).isClosed
  have cb : IsClosed B := (isCompact_Icc.image K.continuous).isClosed
  have na : A.Nonempty := (nonempty_Icc.mpr lr.le).image _
  have nb : B.Nonempty := (nonempty_Icc.mpr rl.le).image _
  let V := {y | infDist y A < infDist y B}
  have out {y} (hy : y ∈ V) : y ∉ B := fun h => (show infDist y A < infDist y B from hy).not_ge
    ((infDist_zero_of_mem h).trans_le infDist_nonneg)
  have both {y} (hy : y ∈ A) (gy : y ∈ B) : y = K.curve l ∨ y = K.curve r := by
    obtain ⟨s,⟨ls,sr⟩,rfl⟩ := hy
    obtain ⟨t,⟨rt,tl⟩,e⟩ := gy
    rcases ls.eq_or_lt with e | lo
    · exact .inl (congrArg K.curve e.symm)
    rcases sr.eq_or_lt with e | hi
    · exact .inr (congrArg K.curve e)
    exact (knot_distinct K (hi.trans_le rt) (by linarith) e.symm).elim
  have openV : IsOpen V := isOpen_lt (continuous_infDist_pt A) (continuous_infDist_pt B)
  have cover : range K.curve = A ∪ B := arc_pair_cover K lr rl
  refine ⟨V,openV,?_,?_,?_,?_⟩
  · rintro _ ⟨s,⟨ls,sr⟩,rfl⟩
    have mem : K.curve s ∈ A := ⟨s,⟨ls.le,sr.le⟩,rfl⟩
    have off : K.curve s ∉ B := by
      rintro ⟨t,⟨rt,tl⟩,e⟩
      exact knot_distinct K (sr.trans_le rt) (by linarith) e.symm
    exact (infDist_zero_of_mem mem).trans_lt ((cb.notMem_iff_infDist_pos nb).mp off)
  · intro y hy h
    rw [cover] at h
    obtain ⟨s,⟨ls,sr⟩,rfl⟩ := h.resolve_right (out hy)
    refine ⟨s,⟨ls.lt_of_ne ?_,sr.lt_of_ne ?_⟩,rfl⟩
    · rintro rfl
      exact out hy ⟨_,right_mem_Icc.mpr rl.le,K.periodic _⟩
    rintro rfl
    exact out hy ⟨_,left_mem_Icc.mpr rl.le,rfl⟩
  · intro y h hy
    rw [cover] at h
    by_contra off
    exact hy ((infDist_zero_of_mem (h.resolve_right off)).trans_lt ((cb.notMem_iff_infDist_pos nb).mp off))
  intro y hV h hy
  have le : infDist y A ≤ infDist y B :=
    closure_minimal (s := {b | infDist b A < infDist b B})
      (t := {b | infDist b A ≤ infDist b B}) (by
        intro y hy
        change infDist y A ≤ infDist y B
        exact (show infDist y A < infDist y B from hy).le)
      (isClosed_le (continuous_infDist_pt A) (continuous_infDist_pt B)) hV
  rw [cover] at h
  rcases h with mem|mem
  · apply both mem
    exact (cb.mem_iff_infDist_zero nb).mpr (le_antisymm ((le_of_not_gt hy).trans_eq
      (infDist_zero_of_mem mem)) infDist_nonneg)
  exact both ((ca.mem_iff_infDist_zero na).mpr (le_antisymm
    (le.trans_eq (infDist_zero_of_mem mem)) infDist_nonneg)) mem

theorem taper_translate {x y : ℝ} (h : K.curve x = K.curve y) (c : ℝ) :
    K.curve (x+c) = K.curve (y+c) := by
  have eq : Int.fract x = Int.fract y :=
    K.embedded ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      ((knot_fract K x).trans (h.trans (knot_fract K y).symm))
  have aux (u : ℝ) : K.curve (Int.fract u + c) = K.curve (u+c) := by
    rw [Int.fract, sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u+c) ⌊u⌋
  rw [← aux x,← aux y,eq]

end
end Tame.Ray.Box.Common

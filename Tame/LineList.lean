module

public import Tame.LineAvoid

@[expose] public section

/-!
# Excluding lines that carry straight subarcs

Two rational parameter times inside a nontrivial straight subarc
determine its supporting line. Thus one countable list suffices for all
such lines and any additional countably many prescribed lines.
-/
namespace Tame.Ray.Box
open Set
noncomputable section
variable (K : Knot) {τ w L : ℝ}

/-- Two distinct points of a line determine that same spatial line. -/
theorem chord_line {A V X Y : Space}
    (hx : X ∈ axisLine A V) (hy : Y ∈ axisLine A V) (ne : X ≠ Y) :
    axisLine X (Y-X) = axisLine A V := by
  let M := Submodule.span ℝ {V}
  change X - A ∈ M at hx
  change Y - A ∈ M at hy
  have diff : Y-X ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem hy hx
  obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp diff
  have rn : r ≠ 0 := by
    intro z
    rw [z,zero_smul] at er
    exact (sub_ne_zero.mpr ne.symm) er.symm
  ext Z
  change Z-X ∈ Submodule.span ℝ {Y-X} ↔ Z-A ∈ M
  rw [← er,Submodule.span_singleton_smul_eq rn.isUnit]
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using M.add_mem h hx
  · intro h
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem h hx

def rationalLines : Set (Set Space) :=
  range fun p : ℚ × ℚ => axisLine (K.curve p.1) (K.curve p.2 - K.curve p.1)

theorem rational_of_arc (l : LineParam) {a b : ℝ} (lt : a < b)
    (arc : ∀ t ∈ Icc a b, K.curve t ∈ through K l) :
    through K l ∈ rationalLines K := by
  obtain ⟨q,aq,qb⟩ := exists_rat_btwn lt
  obtain ⟨r,qr,up⟩ := exists_rat_btwn (lt_min qb (lt_add_of_pos_right (q:ℝ) zero_lt_one))
  obtain ⟨rb,small⟩ := lt_min_iff.mp up
  exact ⟨(q,r),chord_line (A := K.curve l.1) (V := l.2) (arc q ⟨aq.le,qb.le⟩)
    (arc r ⟨(aq.trans qr).le,rb.le⟩) (knot_distinct K qr small)⟩

theorem avoid_list (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hL : 0 < L) (S : Set (Set Space)) (hS : S.Countable) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x true * C x = L →
        through K (wz K hw hs x) ∉ S ∧
        ∀ a b : ℝ, a < b → ∃ t ∈ Icc a b, K.curve t ∉ through K (wz K hw hs x) := by
  let T := (S ∪ rationalLines K) ∩ range (through K)
  have rat : (rationalLines K).Countable := countable_range (fun p : ℚ × ℚ =>
    axisLine (K.curve p.1) (K.curve p.2 - K.curve p.1))
  letI : Countable T := ((hS.union rat).mono (show T ⊆ _ from inter_subset_left)).to_subtype
  have rep (j : T) : ∃ l, through K l = j.val := j.property.2
  choose P hP using rep
  obtain ⟨C,cC,sC,bounds,exclude⟩ := avoid_lines K ht hw hs hL P
  refine ⟨C,cC,sC,bounds,?_⟩
  intro x hit
  have out : through K (wz K hw hs x) ∉ S ∪ rationalLines K := by
    intro inside
    let j : T := ⟨_,inside,mem_range_self _⟩
    exact exclude x hit j (hP j).symm
  refine ⟨fun h => out (Or.inl h),?_⟩
  intro a b lt
  by_contra! arc
  exact out (Or.inr (rational_of_arc K _ lt arc))

end
end Tame.Ray.Box

module
public import WeakSakuma

/-!
# Affine pieces of the multiply wound square rim

The floor of the unwrapped angle lies between zero and the signed
winding, in either order. For each integer in that interval one uses
the four affine sides of the square.
-/

@[expose] public section
namespace WeakSakuma
open Set
noncomputable section

theorem squareParam_pieces :
    ∃ u v : Bool × Bool → ℝ × ℝ, ∀ t : ℝ, ∃ i, squareParam t = u i + t • v i := by
  let u : Bool × Bool → ℝ × ℝ
    | (false,false) => (1,1)
    | (false,true) => (-1,3)
    | (true,false) => (-5,-1)
    | (true,true) => (1,-7)
  let v : Bool × Bool → ℝ × ℝ
    | (false,false) => (-8,0)
    | (false,true) => (0,-8)
    | (true,false) => (8,0)
    | (true,true) => (0,8)
  refine ⟨u,v,fun t => ?_⟩
  unfold squareParam
  split_ifs
  · exact ⟨(false,false),by simp [u,v]; ring⟩
  · exact ⟨(false,true),by simp [u,v]; ring⟩
  · exact ⟨(true,false),by simp [u,v]; ring⟩
  exact ⟨(true,true),by simp [u,v]; ring⟩

theorem rim_floor (m : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ⌊(m:ℝ)*t⌋ ∈ Icc (min 0 m) (max 0 m) := by
  have lo : ((min 0 m : ℤ) : ℝ) ≤ (m:ℝ)*t := by
    push_cast
    rcases le_total 0 (m:ℝ) with h | h
    · rw [min_eq_left h]; exact mul_nonneg h h0
    rw [min_eq_right h]
    nlinarith
  have hi : (m:ℝ)*t ≤ ((max 0 m : ℤ) : ℝ) := by
    push_cast
    rcases le_total 0 (m:ℝ) with h | h
    · rw [max_eq_right h]; exact mul_le_of_le_one_right h h1
    rw [max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg h h0
  exact ⟨Int.le_floor.mpr lo,Int.cast_le.mp ((Int.floor_le _).trans hi)⟩

/-- A finite choice of affine formulas for any signed integer winding. -/
theorem rim_pieces (m : ℤ) :
    ∃ (ι : Type) (_ : Finite ι) (u v : ι → ℝ × ℝ),
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ i, rim (m • modOne t) = u i + t • v i := by
  obtain ⟨u,v,h⟩ := squareParam_pieces
  let K := ↥(Icc (min 0 m) (max 0 m))
  refine ⟨K × Bool × Bool,inferInstance,
    fun i => u i.2 - (i.1.val : ℝ) • v i.2,fun i => (m:ℝ) • v i.2,?_⟩
  intro t h0 h1
  let n : K := ⟨_,rim_floor m h0 h1⟩
  let r := (m:ℝ)*t - n.val
  have er : (m:ℝ)*t = r + n.val := (sub_add_cancel _ _).symm
  have hr : r ∈ Icc (0:ℝ) 1 := by
    change (m:ℝ)*t - ↑⌊(m:ℝ)*t⌋ ∈ Icc (0:ℝ) 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one ((m:ℝ)*t)]⟩
  obtain ⟨i,hi⟩ := h r
  refine ⟨(n,i),?_⟩
  rw [← modOne_zmul,er,modOne_add,modOne_integer,add_zero,
    show rim (modOne r) = squareParam r from square_apply hr,hi]
  change u i + r • v i = u i - (n.val:ℝ) • v i + t • (m:ℝ) • v i
  unfold r
  module

end
end WeakSakuma
end

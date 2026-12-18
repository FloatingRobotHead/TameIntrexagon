module

public import RegularLinear
public import Tame.Stability

@[expose] public section
/-!
# Periodic linear interpolation

For a sufficiently short step, on each mesh interval compare both
the curve and the linear interpolant with the same affine function.
The difference is Lipschitz with constant at most twice the error
in the secant estimate. The grid includes both ends of each cell.
-/
namespace Tame.Grid
open Set
noncomputable section

def interp (K : Knot) (N : ℝ) (x : ℝ) : Space :=
  edge (K.curve ((⌊x*N⌋ : ℝ)/N)) (K.curve (((⌊x*N⌋ : ℝ)+1)/N)) (Int.fract (x*N))

variable {K : Knot} {N : ℝ}

theorem cell (K : Knot) (hN : 0 < N) (i : ℤ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    interp K N ((i+s)/N) = edge (K.curve (i/N)) (K.curve ((i+1:ℝ)/N)) s := by
  unfold interp
  rw [div_mul_cancel₀ _ hN.ne']
  rcases hs.2.eq_or_lt with eq|lt
  · subst s
    have e : (i:ℝ) + 1 = ↑(i+1:ℤ) := by push_cast; rfl
    rw [e,Int.floor_intCast,Int.fract_intCast,edge_zero,edge_one]
  have fi : ⌊(i:ℝ) + s⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith [hs.1],by linarith⟩
  have fr : Int.fract ((i:ℝ)+s) = s := by rw [Int.fract,fi]; ring
  rw [fi,fr]

theorem periodic (K : Knot) (n : ℕ) : Function.Periodic (interp K (n+3)) 1 := by
  intro x
  let N : ℝ := n+3
  have hn : 0 < N := by unfold N; positivity
  let i : ℤ := n+3
  have eq : (i:ℝ) = N := by unfold N i; push_cast; rfl
  change interp K N (x+1) = interp K N x
  unfold interp
  rw [show (x+1)*N = x*N + (i:ℝ) by rw [eq]; ring,
    Int.floor_add_intCast,Int.fract_add_intCast,Int.cast_add,eq]
  rw [show ((⌊x*N⌋:ℝ)+N)/N = (⌊x*N⌋:ℝ)/N + 1 by field_simp,
      show ((⌊x*N⌋:ℝ)+N+1)/N = ((⌊x*N⌋:ℝ)+1)/N+1 by field_simp; ring,
      K.periodic,K.periodic]

theorem cell_error (hN : 0 < N) (i : ℤ) {ε : ℝ} {v : Space}
    (linear : ∀ x ∈ Icc ((i:ℝ)/N) ((i+1:ℝ)/N),
      ∀ y ∈ Icc ((i:ℝ)/N) ((i+1:ℝ)/N),
        ‖K.curve y - K.curve x - (y-x) • v‖ ≤ ε * |y-x|)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (interp K N ((i+s)/N) - K.curve ((i+s)/N))
      (interp K N ((i+t)/N) - K.curve ((i+t)/N)) ≤ 2*ε/N * |s-t| := by
  have m (u) (hu : u ∈ Icc (0:ℝ) 1) : ((i:ℝ)+u)/N ∈ Icc ((i:ℝ)/N) ((i+1:ℝ)/N) :=
    ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right hu.1) hN.le,
      div_le_div_of_nonneg_right (add_le_add_right hu.2 _) hN.le⟩
  have le : (i:ℝ)/N ≤ ((i:ℝ)+1)/N := div_le_div_of_nonneg_right (by linarith) hN.le
  have L := linear _ (left_mem_Icc.mpr le) _ (right_mem_Icc.mpr le)
  have R := linear _ (m t ht) _ (m s hs)
  let A := K.curve (((i:ℝ)+1)/N) - K.curve (i/N) - (((i:ℝ)+1)/N-i/N) • v
  let B := K.curve ((i+s)/N) - K.curve ((i+t)/N) - (((i:ℝ)+s)/N-(i+t)/N) • v
  rw [cell K hN i s hs,cell K hN i t ht,dist_eq_norm]
  have eq : edge (K.curve (i/N)) (K.curve (((i:ℝ)+1)/N)) s - K.curve ((i+s)/N) -
      (edge (K.curve (i/N)) (K.curve (((i:ℝ)+1)/N)) t - K.curve ((i+t)/N)) =
      (s-t) • A - B := by
    unfold edge A B
    simp only [div_eq_mul_inv]
    module
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left L (abs_nonneg (s-t))) R).trans ?_
  rw [show ((i:ℝ)+1)/N - i/N = 1/N by ring,
      show ((i:ℝ)+s)/N - (i+t)/N = (s-t)/N by ring,
      abs_of_pos (one_div_pos.mpr hN),abs_div,abs_of_pos hN]
  exact le_of_eq (by ring)

end
end Tame.Grid

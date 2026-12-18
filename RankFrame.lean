module

public import FrameAlternatives

@[expose] public section

/-!
# The affine map of a noncollinear frame has rank at least two

The four model vertices are sent exactly to the actual four vertices.
Any line containing the affine image would therefore be the line WZ.
Point-to-line distance varies continuously because W and Z are distinct.
-/
namespace Tame.Ray.Box
open Set Topology Lift Model
noncomputable section

def modelLinear : Point →ₗ[ℝ] Space where
  toFun := toSpace
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro c x; ext i; fin_cases i <;> rfl

def evalFrame (v : Fin 4 → Space) (p : ℝ) : Point →ᵃ[ℝ] Space :=
  (frameMap (v 0) (v 1) (v 2) (v 3) p).comp modelLinear.toAffineMap

theorem evalFrame_apply (v : Fin 4 → Space) (p : ℝ) (q : Point) :
    evalFrame v p q = frameMap (v 0) (v 1) (v 2) (v 3) p (toSpace q) := rfl

theorem continuous_evalFrame (p : ℝ) :
    Continuous (fun z : (Fin 4 → Space) × Point => evalFrame z.1 p z.2) := by
  simp_rw [evalFrame_apply,frameMap_apply]
  fun_prop

theorem vertex_mem_evalFrame (v : Fin 4 → Space) (p : ℝ) (j : Fin 4) :
    v j ∈ range (evalFrame v p) := by
  let Q (k : Fin 6) := vertex p 0 0 k
  have m (k : Fin 6) : evalFrame v p (Q k) = framePoints (v 0) (v 1) (v 2) (v 3) p 0 0 k :=
    frameMap_projection _ _ _ _ _ _ _ _
  fin_cases j
  · exact ⟨_,m 4⟩
  · exact ⟨_,m 1⟩
  · exact ⟨_,m 3⟩
  · exact ⟨_,m 2⟩

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

theorem rank_evalFrame (p : ℝ) (off : ¬ CollinearFrame K hw hs x) :
    ∀ P v, ¬ range (evalFrame (vertices K w x) p) ⊆ axisLine P v := by
  intro P v sub
  have on (i : Fin 4) : vertices K w x i ∈ axisLine P v := sub (vertex_mem_evalFrame _ _ _)
  have nz : vertices K w x 2 ≠ vertices K w x 3 :=
    (sub_ne_zero.mp (chord_ne K hw hs x)).symm
  apply off
  intro i
  rw [wz_line]
  change vertices K w x i ∈ axisLine (vertices K w x 2) (vertices K w x 3 - vertices K w x 2)
  rw [chord_line (on 2) (on 3) nz]
  exact on i

theorem open_rank (hw : 0 < w) (hs : w < 1/2) :
    IsOpen {x : FrameBase τ | ¬ CollinearFrame K hw hs x} := by
  suffices closed : IsClosed {x : FrameBase τ | CollinearFrame K hw hs x} from closed.isOpen_compl
  unfold CollinearFrame
  rw [setOf_forall]
  apply isClosed_iInter
  intro i
  simp_rw [wz_line, (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
  exact isClosed_eq (lineCode_eval_continuous (K.continuous.comp (start_continuous true))
    (chord_continuous K w) (chord_ne K hw hs)
    ((continuous_apply i).comp (vertices_continuous K w))) continuous_const

end
end Tame.Ray.Box

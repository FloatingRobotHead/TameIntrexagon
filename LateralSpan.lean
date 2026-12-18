module

public import Tame.Statement

@[expose] public section

/-!
# Full span after lateral displacement

Correct the station functional by subtracting its response to motion
along n. The residual lateral displacement then separates the two
displaced edge vectors, and the off-plane point supplies the third
independent direction.
-/

namespace Tame.Triangle

theorem lateral_span {P : Fin 5 → Space} {h : Fin 5 → ℝ} {L X H : Space →ₗ[ℝ] ℝ}
    {M n : Space} {c d a : ℝ} (plane : ∀ i, H (P i) = d) (line : ∀ i, X (P i) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1) (ne : L (P 2-P 0) ≠ 0)
    (eq2 : h 2 - h 0 = c * L (P 2-P 0)) (eq3 : h 3 - h 0 = 1+c*L (P 3-P 0)) :
    let Q := fun i => P i + h i • n
    Submodule.span ℝ {M-Q 0,Q 2-Q 0,Q 3-Q 0} = ⊤ := by
  intro Q
  let K := L - L n • X
  let F := X - c • K
  have qh (i) : H (Q i) = d := by simp [Q,plane,hn]
  have qx (i) : X (Q i-Q 0) = h i - h 0 := by simp [Q,line,xn]
  have qk (i) : K (Q i-Q 0) = L (P i-P 0) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,qx,smul_eq_mul]
    simp only [Q,map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have qf (i) : F (Q i-Q 0) = h i - h 0 - c * L (P i-P 0) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,qx,qk,smul_eq_mul]
  have nz : Q 2-Q 0 ≠ 0 := fun eq => ne (by rw [← qk,eq,map_zero])
  let W := Submodule.span ℝ {M-Q 0,Q 2-Q 0,Q 3-Q 0}
  let V := W ⊓ H.ker
  have v2 : Q 2-Q 0 ∈ V := ⟨Submodule.subset_span (by simp), by simp [qh]⟩
  have v3 : Q 3-Q 0 ∈ V := ⟨Submodule.subset_span (by simp), by simp [qh]⟩
  have step₁ : Submodule.span ℝ {Q 2-Q 0} < V := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v2)) ?_
    intro eq
    have sub : Submodule.span ℝ {Q 2-Q 0} ≤ F.ker :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simp [qf,eq2]))
    rw [eq] at sub
    have contra : F (Q 3-Q 0) = 0 := sub v3
    simp [qf,eq3] at contra
  have step₂ : V < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have mem : M-Q 0 ∈ V := by rw [eq]; exact Submodule.subset_span (by simp)
    exact off (by simpa [qh,sub_eq_zero] using mem.2)
  have dim₁ := Submodule.finrank_lt_finrank_of_lt step₁
  rw [finrank_span_singleton (K := ℝ) nz] at dim₁
  have dim₂ := Submodule.finrank_lt_finrank_of_lt step₂
  change W = ⊤
  by_contra ht
  have dim₃ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,finrank_euclideanSpace_fin] at dim₃
  omega

end Tame.Triangle

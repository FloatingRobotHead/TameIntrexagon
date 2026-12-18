module

public import AnnulusLift
public import AnnulusPolar

@[expose] public section

/-! Any two continuous circle coordinates on a planar annulus satisfy
a nontrivial integral relation modulo continuous real lifts. -/
namespace Tame
open Set
noncomputable section
local notation "𝕋" => AddCircle (1:ℝ)

theorem annulus_dependent (c : ℝ × ℝ) {r R : ℝ} (hr : 0 < r) (lt : r < R)
    (f g : C({x : ℝ × ℝ | r < dist x c ∧ dist x c < R}, 𝕋)) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      ∃ h : C({x : ℝ × ℝ | r < dist x c ∧ dist x c < R},ℝ), ∀ x,
        (h x : 𝕋) = m • f x + n • g x := by
  obtain ⟨e⟩ := annulus_polar c hr lt
  obtain ⟨m,n,hne,h,eq⟩ := cylinder_dependent lt (f.comp ⟨_,e.symm.continuous⟩)
    (g.comp ⟨_,e.symm.continuous⟩)
  refine ⟨m,n,hne,h.comp ⟨_,e.continuous⟩,fun x => ?_⟩
  have h0 := eq (e x)
  change (h (e x) : 𝕋) = m • f (e.symm (e x)) + n • g (e.symm (e x)) at h0
  rw [e.symm_apply_apply] at h0
  exact h0

end
end Tame

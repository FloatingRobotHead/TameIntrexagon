module

public import CylinderBase
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! Integer translation along the cylinder and inclusion of the closed strip. -/
namespace Tame.Cylinder
noncomputable section
variable {S : Type}

def move (n : ℤ) (z : S × ℝ) : S × ℝ := (z.1, z.2 + n)

def embed (x : S × unitInterval) : S × ℝ := (x.1, x.2.val)

theorem period_cover (z : S × ℝ) : ∃ n : ℤ, ∃ p : S × unitInterval,
    z = move n (embed p) := by
  refine ⟨⌊z.2⌋,(z.1,⟨Int.fract z.2,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩),?_⟩
  exact Prod.ext rfl (sub_add_cancel z.2 (⌊z.2⌋ : ℝ)).symm

end
end Tame.Cylinder

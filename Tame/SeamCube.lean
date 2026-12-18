module

public import Tame.GridDegree
public import Tame.CubeMesh

@[expose] public section

/-!
# The parity obstruction on a compact cube

Discontinuities of the colors are allowed. The only local hypothesis is
that at each point some one color is constant on a neighborhood.
-/
namespace Tame.Grid
open Filter Topology Function
variable {ι : Type} [Fintype ι]

theorem seam_cube (g : ι → (ι → Time) → ZMod 2) (i : ι)
    (wall : ∀ j, j ≠ i → ∀ x : ι → Time, (x j = 0 → g j x = 1) ∧ (x j = 1 → g j x = 0))
    (jump : ∀ x y : ι → Time, x i = 0 → y i = 1 → (∀ j, j ≠ i → x j = y j) →
      g i y = g i x + 1)
    (period : ∀ x y : ι → Time, x i = 0 → y i = 1 → (∀ j, j ≠ i → x j = y j) →
      ∀ j, j ≠ i → g j y = g j x)
    (locality : ∀ x : ι → Time, ∃ j : ι, ∀ᶠ y in 𝓝 x, g j y = g j x) : False := by
  classical
  obtain ⟨N,t,t0,tN,cells⟩ := mesh g locality
  let f (j : ι) (p : Pt ι) := g j (t ∘ p)
  have same (p : Pt ι) (j : ι) (ne : j ≠ i) :
      (t ∘ update p i 0) j = (t ∘ update p i N) j := by simp [ne]
  refine grid_impossible (f := f) (N := N) i ?_ ?_ ?_ cells
  · intro j ne p
    obtain ⟨a,b⟩ := wall j ne (t ∘ p)
    exact ⟨fun h => a (by simp [h,t0]),fun h => b (by simp [h,tN])⟩
  · intro p
    exact jump _ _ (by simp [t0]) (by simp [tN]) (same p)
  · intro j ne p
    exact period _ _ (by simp [t0]) (by simp [tN]) (same p) j ne

end Tame.Grid

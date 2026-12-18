module

public import Coalescent
public import AllCuts

@[expose] public section

/-!
# Passing a fixed rear level to a coalescent frame

The physical frames and their line parameters may come from different
box widths. At the limit only the four collinearities and the vanishing
front gap are needed to identify the limiting rear key.
-/
namespace Tame.Ray.Box.Rear
open Set Filter Topology
noncomputable section
variable (K : Knot) {τ : ℝ}

theorem freeKey_boundary {x : FrameBase τ} {l : LineParam}
    (zero : (x.2 false).val = 0) (on : ∀ k, vertices K 0 x k ∈ through K l) :
    freeKey K (x,l) = boundaryKey K x l := by
  have z : freeMark K (x,l) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact ((axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)).mp (on j)
  simp [freeKey,z,freePair,boundaryKey,increase,zero]

theorem boundary_mem_slice {W : ℕ → ℝ} (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (f : ℕ → FrameBase τ → ℝ) {t : ℝ} {α : Type*} {p : Filter α} [p.NeBot]
    {a : α → ℕ} {x : α → FrameBase τ} {x' : FrameBase τ} {l : LineParam}
    (xf : Tendsto (fun n => physicalFrame (hw (a n)) (hs (a n)) (x n)) p (𝓝 x'))
    (lf : Tendsto (fun n => wz K (hw (a n)) (hs (a n)) (x n)) p (𝓝 l))
    (eq : ∀ᶠ n in p, growth K (hw (a n)) (hs (a n)) (x n) true * f (a n) (x n) = t)
    (zero : (x'.2 false).val = 0) (on : ∀ k, vertices K 0 x' k ∈ through K l) :
    boundaryKey K x' l ∈ PhysicalSlice K hw hs f true t := by
  have lim := ((freeKey_cont K).tendsto (x',l)).comp (xf.prodMk_nhds lf)
  rw [freeKey_boundary K zero on] at lim
  apply mem_closure_of_tendsto lim
  exact eq.mono fun n h => ⟨a n,x n,h,physicalKey_formula K _ _ _⟩

end
end Tame.Ray.Box.Rear

module

public import ConeFormula
public import ConeColumns

@[expose] public section

/-! The cone of a limiting record on the given embedded curve.
The two independent active columns control the normalized heights.
There is no estimate on the rate of convergence of the six times. -/
namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem target_cont_at (H : Space →ₗ[ℝ] ℝ) (F : Field) (cf : ∀ i, Continuous (F i))
    {z : TestPoint D.τ} (hz : z ∈ D.S) : ContinuousAt (D.target H F) z := by
  have cx := (vertices_continuous K D.w (τ := D.τ)).comp
    (continuous_fst (X := FrameBase D.τ) (Y := Time × Time × ℝ × ℝ))
  have cont (i : Bool) := (H.continuous_of_finiteDimensional.comp
    ((cf i).comp (cx.prodMk (D.value_cont i)))).continuousAt (x := z)
  exact ((cont false).div (D.distAt_cont false).continuousAt (D.distAt_ne false hz)).prodMk_nhds
    ((cont true).div (D.distAt_cont true).continuousAt (D.distAt_ne true hz))

theorem cone_of_shifted (F : Field) (cf : ∀ i, Continuous (F i))
    {P : Set Space} (A : PlaneEquation P) {x : D.S}
    (r : D.Real x.val) (s : D.strict x.val)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P)
    {u : ℕ → ℝ} {z : ℕ → TestPoint D.τ}
    (pos : ∀ j, 0 < u j) (tz : Tendsto z atTop (𝓝 x.val))
    (eq : ∀ j, z j ∈ D.shifted F (u j)) :
    D.cone A.H A.d x.val (D.target A.H F x.val) := by
  let height := fun t => A.H (K.curve t) - A.d
  refine inCone_of_scaled_records (l := atTop (α := ℕ))
    (r := fun j => D.cols (z j)) (v := fun j => D.target A.H F (z j))
    (h := fun j k => height (D.time (z j) k)) (δ := u)
    (fun k => (D.cols_cont_at r k).tendsto.comp tz)
    ((D.target_cont_at A.H F cf x.property).tendsto.comp tz)
    (cone_two_active A.plane on sp modelToCyclic modelToCyclic_injective)
    (D.cols_independent r) ?_ (Eventually.of_forall pos) ?_
  · rw [eventually_all]
    intro k
    exact (((D.time_cont k).tendsto x.val).comp tz).eventually
      (eventually_allowed_at height (D.time x.val k))
  · exact (tz.eventually (D.shifted_mix F A.H A.d r s)).mono
      (fun j h => h (u j) (pos j) (eq j))

end
end Tame.Ray.Box.ConeTest

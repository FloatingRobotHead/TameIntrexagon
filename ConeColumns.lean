module

public import ConeTest

@[expose] public section

/-!
# Continuity and independence of the signed columns

The two station factors are strictly greater than one at a realized
record. Thus the divisions in the signed columns are continuous there.
-/
namespace Tame.Ray.Box.ConeTest
open Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem time_cont (i : Fin 6) : Continuous (fun z => D.time z i) :=
  (continuous_apply (modelToCyclic i)).comp (timesOf_cont D.hw D.hs)

theorem distAt_cont (i : Bool) : Continuous (D.distAt i) := by
  have cv : Continuous (fun z : TestPoint D.τ => vertices K D.w z.1) :=
    (vertices_continuous K D.w).comp continuous_fst
  have hh := (D.scale_cont i).comp (cv.prodMk (D.value_cont i))
  exact hh

theorem sample_cont (i : Bool) : Continuous (D.sample i) :=
  ((continuous_nominal D.hc D.μ D.κ i).comp
    (((vertices_continuous K D.w).comp continuous_fst).prodMk (D.value_cont i))).add
      ((D.ce i).comp (continuous_fst.prodMk (D.value_cont i)))

theorem cols_cont_at {z : TestPoint D.τ} (r : D.Real z) (i : Fin 6) :
    ContinuousAt (fun y => D.cols y i) z :=
  signedCols_tendsto D.p ((D.distAt_cont false).tendsto z) ((D.distAt_cont true).tendsto z)
    ((D.sample_cont false).tendsto z) ((D.sample_cont true).tendsto z)
    (zero_lt_one.trans r.fit.beyondRed).ne' (zero_lt_one.trans r.fit.beyondBlue).ne' i

theorem cols_independent {z : TestPoint D.τ} (r : D.Real z) :
    Displacement.Independent (D.cols z) :=
  signedCols_independent r.fit.sectors

end
end Tame.Ray.Box.ConeTest

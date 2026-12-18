module
public import ChartPatch
public import Puncture

/-!
# Local sections around a deleted point at the top level
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Radial
noncomputable section
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  (H : P.Rise f)

theorem local_trivial (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (p : H.B.X) (U : Set H.B.X) (u : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ LocalTrivial ↥(W \ {p}) := by
  by_cases inside : p ∈ H.interiorSet
  · obtain ⟨e,src,_⟩ := P.local_projection cf H.r.q p inside
    obtain ⟨W,mem,sub,r,hr,⟨g⟩⟩ := puncture_patch e p src U u
    refine ⟨W,mem,sub,?_⟩
    intro Y _ q cov onto
    exact LocalTrivial.homeomorph (X := ↥(Metric.ball (e p) r \ {e p}))
      (by intro Z _ t ht st; exact LocalTrivial.ball (e p) hr t ht st) g q cov onto
  obtain ⟨e,src,bd⟩ := charts p inside
  obtain ⟨W,mem,sub,r,hr,⟨g⟩⟩ := puncture_patch e p src U u
  refine ⟨W,mem,sub,?_⟩
  intro Y _ q cov onto
  exact LocalTrivial.homeomorph (X := ↥(Metric.ball (e p) r \ {e p}))
    (by intro Z _ t ht st; exact LocalTrivial.halfBall (e p) ((bd p src).mp inside) hr t ht st) g q cov onto

end
end WeakSakuma.Presentation.Rise
end

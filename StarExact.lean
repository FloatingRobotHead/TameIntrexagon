module
public import StarLocal
public import LocalTrivialChart

/-!
# Exact transition cocycles on every vertex link
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Topology Radial
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem link_exact (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) :
    Terminal.CoversExact (fun i : {i : D.V // i ≠ v} => D.star v ∩ D.star i.val) :=
  D.link_exact_of_trivial (H.local_trivial cf charts) v

end
end WeakSakuma.Presentation.Rise.Triangulation
end

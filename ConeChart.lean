module

public import ConePath

@[expose] public section

/-! Reparametrizing the records at a chosen level, including the
displaced records. The four physical points do not move. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot}

structure Chart (D R : ConeTest K) where
  f : TestPoint D.τ → TestPoint R.τ
  cf : Continuous f
  original : ∀ x ∈ D.S, f x ∈ R.S
  vertices_eq : ∀ x ∈ D.S, vertices K R.w (f x).1 = vertices K D.w x.1
  moved : ∀ F e, ∀ x ∈ D.shifted F e, f x ∈ R.shifted F e

def Chart.id (D : ConeTest K) : Chart D D :=
  ⟨fun x => x,continuous_id,fun _ h => h,fun _ _ => rfl,fun _ _ _ h => h⟩

end
end Tame.Ray.Box.ConeTest

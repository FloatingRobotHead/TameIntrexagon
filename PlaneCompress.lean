module

public import PlaneCellTree
public import PlaneEngulf

@[expose] public section

/-! Shrink a compact subset of a bounded complementary domain into any
neighborhood of a chosen point. Near that point the map is a homothety. -/
namespace Tame
open Set Filter Topology
local notation "P" => (ℝ × ℝ)

theorem plane_compress {K E V : Set P} {a p : P}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a)
    (hp : p ∈ pathComponentIn Kᶜ a) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : P ≃ₜ P, EqOn G id (pathComponentIn Kᶜ a)ᶜ ∧ MapsTo G E V ∧ G p = p ∧
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ x in 𝓝 p, G x = p + t • (x-p) := by
  obtain ⟨s,inside,out,cp',cv,ne,no3,conn,ext⟩ := PlaneHull.cell_tree cl ck ha bounded
    (cp.insert p) (insert_subset hp sub)
  have m := inside.trans interior_subset
  obtain ⟨G,fix,maps,rest⟩ := plane_engulf cp' cv ne no3 conn ext
    (cl.isOpen_compl.pathComponentIn a) out (m (mem_insert _ _)) ov pv
  exact ⟨G,fix,fun _ hx => maps (m (Or.inr hx)),rest⟩

end Tame

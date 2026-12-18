module

public import SeparatorLift
public import PlaneMinimal

@[expose] public section

/-! A compact set that separates two points in the plane contains a
minimal connected separator. -/
namespace Tame
open Set

theorem connected_separator {X : Type*} [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    {K : Set X} (hc : IsCompact K) {a b : X} (sep : ¬JoinedIn Kᶜ a b) :
    ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧ ¬JoinedIn Cᶜ a b ∧
      ∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ a b := by
  obtain ⟨C,hC,c,p,m⟩ := plane_minimal hc sep
  exact ⟨C,hC,c,isConnected_minimal_separator c.isClosed p m,p,m⟩

theorem plane_separator {K : Set (ℝ × ℝ)} (hc : IsCompact K) {a b : ℝ × ℝ}
    (_ha : a ∉ K) (_hb : b ∉ K) (sep : ¬JoinedIn Kᶜ a b) :
    ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧ ¬JoinedIn Cᶜ a b ∧
      ∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ a b :=
  connected_separator hc sep

end Tame

module

public import Tame.Continuation
public import Tame.Glue

@[expose] public section

/-!
# A full continuum of levels from signed tests

If a compact set forces a zero of every continuous real test with prescribed
strict signs on the endpoint fibers, one connected component of the compact
set attains every level. No metric or local connectedness is needed.
-/

namespace Tame.Continuation
open Set Topology

theorem connected_levels {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {S : Set X} (hc : IsCompact S) (t : X → Time) (ct : Continuous t)
    (force : ∀ F : X → ℝ, Continuous F →
      (∀ x, t x = 0 → F x < 0) → (∀ x, t x = 1 → 0 < F x) → ∃ x ∈ S, F x = 0) :
    ∃ C ⊆ S, IsCompact C ∧ IsConnected C ∧ ∀ u : Time, ∃ x ∈ C, t x = u := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let T (u : Time) := {x : S | t x.val = u}
  have cs : Continuous (fun x : S => t x.val) := ct.comp continuous_subtype_val
  have closed (u : Time) : IsClosed (T u) := isClosed_eq cs continuous_const
  have unavoidable : Unavoidable T := by
    intro tag _ fibers
    by_contra! miss
    have avoid (x : S) : t x.val ≠ tag x := miss x
    have tagc : Continuous tag := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have h : ∀ᶠ y in 𝓝 x, tag y = tag x :=
        (fibers (tag x)).isOpen.mem_nhds (show x ∈ {y | tag y = tag x} from rfl)
      exact (continuousAt_const (y := tag x)).congr (h.mono (fun _ he => he.symm))
    let A := (Subtype.val : S → X) '' {x | t x.val ≤ tag x}
    let B := (Subtype.val : S → X) '' {x | tag x ≤ t x.val}
    let L := {x : X | t x = 0}
    let H := {x : X | t x = 1}
    have ca : IsClosed A := ((isClosed_le cs tagc).isCompact.image continuous_subtype_val).isClosed
    have cb : IsClosed B := ((isClosed_le tagc cs).isCompact.image continuous_subtype_val).isClosed
    have cl : IsClosed L := isClosed_eq ct continuous_const
    have ch : IsClosed H := isClosed_eq ct continuous_const
    have dis : Disjoint (A ∪ L) (B ∪ H) := by
      apply disjoint_left.mpr
      rintro x (⟨y,hy,rfl⟩|hl) (⟨z,hz,h⟩|hh)
      · have zy : z = y := Subtype.ext h
        subst z
        exact avoid y (le_antisymm hy hz)
      · exact avoid y (le_antisymm hy (show tag y ≤ t y.val from
          (show t y.val = 1 from hh).symm ▸ (show tag y ≤ 1 from (tag y).property.2)))
      · subst x
        exact avoid z (le_antisymm (show t z.val ≤ tag z from
          (show t z.val = 0 from hl).symm ▸ (show 0 ≤ tag z from (tag z).property.1)) hz)
      · exact zero_ne_one ((show t x = 0 from hl).symm.trans (show t x = 1 from hh))
    obtain ⟨f,fl,fh,_⟩ := exists_continuous_zero_one_of_isClosed (ca.union cl) (cb.union ch) dis
    obtain ⟨x,hx,zero⟩ := force (fun x => f x - 1/2) (f.continuous.sub continuous_const)
      (fun x h => by rw [fl (show x ∈ A ∪ L from Or.inr h)]; norm_num)
      (fun x h => by rw [fh (show x ∈ B ∪ H from Or.inr h)]; norm_num)
    rcases le_total (t x) (tag ⟨x,hx⟩) with h|h
    · have lo : f x = 0 := fl (show x ∈ A ∪ L from Or.inl ⟨⟨x,hx⟩,h,rfl⟩)
      linarith
    · have hi : f x = 1 := fh (show x ∈ B ∪ H from Or.inl ⟨⟨x,hx⟩,h,rfl⟩)
      linarith
  obtain ⟨x,hx⟩ := (unavoidable_iff T closed).mp unavoidable
  refine ⟨Subtype.val '' connectedComponent x, ?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, ?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro u
    obtain ⟨y,hy,eq⟩ := hx u
    exact ⟨y.val,⟨y,hy,rfl⟩,eq⟩

end Tame.Continuation


module

public import IntervalReduction
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Extending fields off a closed set of frames

Use one closed embedding for the whole real parameter line. This preserves
joint continuity in the frame and the parameter, even on an unbounded line.
-/

namespace Tame.Ray.Box
open Set Topology

private theorem extend_field {X Y : Type} [TopologicalSpace X] [NormalSpace (X × ℝ)]
    [TopologicalSpace Y] [TietzeExtension.{0,0} Y] {S : Set X} (hs : IsClosed S)
    (f : Bool → S × ℝ → Y) (cf : ∀ i, Continuous (f i)) :
    ∃ F : Bool → X × ℝ → Y, (∀ i, Continuous (F i)) ∧
      ∀ i (x : S) (t : ℝ), F i (x.val,t) = f i (x,t) := by
  have he : IsClosedEmbedding (Prod.map (Subtype.val : S → X) (id : ℝ → ℝ)) := by
    refine ⟨hs.isClosedEmbedding_subtypeVal.isEmbedding.prodMap .id, ?_⟩
    rw [range_prodMap, Subtype.range_coe, range_id]
    exact hs.prod isClosed_univ
  choose g hg using fun i => (⟨f i, cf i⟩ : C(S × ℝ, Y)).exists_extension' he
  exact ⟨fun i => g i, fun i => (g i).continuous, fun i x t => congrFun (hg i) (x,t)⟩

theorem extend_normal_field {B : Set FourPoints} (cb : IsCompact B)
    (f : Bool → B × ℝ → Space) (cf : ∀ i, Continuous (f i)) :
    ∃ F : Bool → FourPoints × ℝ → Space, (∀ i, Continuous (F i)) ∧
      ∀ i (x : B) (t : ℝ), F i (x.val,t) = f i (x,t) := by
  letI : TietzeExtension.{0,0} Space :=
    .of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  exact extend_field cb.isClosed f cf

theorem extend_component_field {B : Set FourPoints} (cb : IsCompact B) (b : B)
    (f : Bool → (↥(connectedComponent b) × ℝ) → ℝ) (cf : ∀ i, Continuous (f i)) :
    ∃ F : Bool → B × ℝ → ℝ, (∀ i, Continuous (F i)) ∧
      ∀ i (x : ↥(connectedComponent b)) (t : ℝ), F i (x.val,t) = f i (x,t) := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp cb
  exact extend_field isClosed_connectedComponent.isCompact.isClosed f cf

end Tame.Ray.Box

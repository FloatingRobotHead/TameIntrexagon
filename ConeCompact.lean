module

public import ConeGlobal

@[expose] public section

/-! Compactness and localization of the components that work for every
continuous pair of scalar ray fields. -/

namespace Tame.Ray.Box.ConeTest
open Set
noncomputable section
variable {K : Knot} (D : ConeTest K)

def Works (ok : D.S → ℝ × ℝ → Prop) (b : D.B) :=
  ∀ g : Bool → ↥(connectedComponent b) × ℝ → ℝ,
    (∀ i, Continuous (g i)) → ∃ z : D.S, ∃ hb : D.base z ∈ connectedComponent b,
      ok z (g false (⟨D.base z,hb⟩,D.value false z.val),
            g true (⟨D.base z,hb⟩,D.value true z.val))

/-- Restriction and extension let all components use the same set of tests. -/
theorem works_iff_global (ok : D.S → ℝ × ℝ → Prop) (b : D.B) :
    D.Works ok b ↔ ∀ g : Scalar D.B, (∀ i, Continuous (g i)) →
      ∃ z : D.S, D.base z ∈ connectedComponent b ∧ ok z (D.seen g z) := by
  constructor
  · intro h g cg
    let proj : ↥(connectedComponent b) × ℝ → D.B × ℝ := fun p => (p.1.val,p.2)
    have cp : Continuous proj :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    obtain ⟨z, hz, hw⟩ := h (fun i => g i ∘ proj) (fun i => (cg i).comp cp)
    exact ⟨z, hz, hw⟩
  · intro h g cg
    obtain ⟨F, cF, agree⟩ := extend_component_field D.bcompact b g cg
    obtain ⟨z, hz, hm⟩ := h F cF
    refine ⟨z, hz, ?_⟩
    rw [← agree false ⟨D.base z, hz⟩, ← agree true ⟨D.base z, hz⟩]
    exact hm

theorem works_compact (ok : D.S → ℝ × ℝ → Prop)
    (hc : ∀ g : Scalar D.B, (∀ i, Continuous (g i)) → IsClosed {z : D.S | ok z (D.seen g z)}) :
    IsCompact {b : D.B | D.Works ok b} := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  let Tests := {g : Scalar D.B // ∀ i, Continuous (g i)}
  let hit (g : Tests) := {z : D.S | ok z (D.seen g.val z)}
  have eq : {b : D.B | D.Works ok b} =
      {b : D.B | ∀ g : Tests, ∃ z : D.S, D.base z ∈ connectedComponent b ∧ z ∈ hit g} := by
    ext b
    exact (D.works_iff_global ok b).trans
      ⟨fun h g => h g.val g.property, fun h g cg => h ⟨g, cg⟩⟩
  rw [eq]
  exact (Continuation.universal_components_closed D.base D.base_cont hit
    (fun g => hc g.val g.property)).isCompact

/-- If every global test has a witness over a closed set, a component
meeting that set works for all tests. The set need not be saturated. -/
theorem works_in (ok : D.S → ℝ × ℝ → Prop)
    (hc : ∀ g : Scalar D.B, (∀ i, Continuous (g i)) → IsClosed {z : D.S | ok z (D.seen g z)})
    (U : Set D.B) (hu : IsClosed U)
    (force : ∀ g : Scalar D.B, (∀ i, Continuous (g i)) →
      ∃ z : D.S, D.base z ∈ U ∧ ok z (D.seen g z)) :
    ∃ b ∈ U, D.Works ok b := by
  let ok' (z : D.S) (v : ℝ × ℝ) := D.base z ∈ U ∧ ok z v
  obtain ⟨z₀, _⟩ := force (fun _ _ => 0) (fun _ => continuous_const)
  obtain ⟨b, hb⟩ := D.component_of_fields ⟨z₀.val,z₀.property⟩ ok'
    (fun g cg => (hu.preimage D.base_cont).inter (hc g cg)) force
  have tests := (D.works_iff_global ok' b).mp hb
  obtain ⟨z, hz, hU, _⟩ := tests (fun _ _ => 0) (fun _ => continuous_const)
  refine ⟨D.base z, hU, (D.works_iff_global ok _).mpr ?_⟩
  intro g cg
  obtain ⟨w, hw, _, hwg⟩ := tests g cg
  exact ⟨w, connectedComponent_eq hz ▸ hw, hwg⟩

end
end Tame.Ray.Box.ConeTest

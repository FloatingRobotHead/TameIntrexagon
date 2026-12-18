module

public import ConeTest
public import ComponentChoice
public import ConeExtension

@[expose] public section

/-! Select one component of the four-point data on which every continuous
pair of scalar ray fields has a witness. -/

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Scalar (B : Set FourPoints) := Bool → B × ℝ → ℝ

def seen (g : Scalar D.B) (z : D.S) : ℝ × ℝ :=
  (g false (D.base z, D.value false z.val), g true (D.base z, D.value true z.val))

/-- Each test sees only the two ray values at the observed stations.
A locally constant choice of tests therefore gives one continuous test.
Once the component is selected, extend its fields to the whole base. -/
theorem component_of_fields (h : D.S.Nonempty) (ok : D.S → ℝ × ℝ → Prop)
    (hc : ∀ g : Scalar D.B, (∀ i, Continuous (g i)) → IsClosed {z : D.S | ok z (D.seen g z)})
    (force : ∀ g : Scalar D.B, (∀ i, Continuous (g i)) → ∃ z : D.S, ok z (D.seen g z)) :
    ∃ b : D.B, ∀ g : Bool → ↥(connectedComponent b) × ℝ → ℝ,
      (∀ i, Continuous (g i)) → ∃ z : D.S, ∃ hb : D.base z ∈ connectedComponent b,
        ok z (g false (⟨D.base z,hb⟩,D.value false z.val),
              g true (⟨D.base z,hb⟩,D.value true z.val)) := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  letI : Nonempty D.B := ⟨D.base ⟨h.choose, h.choose_spec⟩⟩
  let Tests := {g : Scalar D.B // ∀ i, Continuous (g i)}
  let hit (g : Tests) := {z : D.S | ok z (D.seen g.val z)}
  have unavoidable (f : D.B → Tests) (hf : IsLocallyConstant f) :
      ∃ z : D.S, z ∈ hit (f (D.base z)) := by
    let field : Scalar D.B := fun i p => (f p.1).val i p
    have joint (i : Bool) : Continuous (field i) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      apply ((f p.1).property i).continuousAt.congr
      filter_upwards [continuous_fst.continuousAt.eventually (hf.eventually_eq p.1)]
        with q hq
      change (f p.1).val i q = (f q.1).val i q
      rw [show f q.1 = f p.1 from hq]
    exact force field joint
  obtain ⟨b, hb⟩ := Continuation.universal_component D.base D.base_cont hit
    (fun g => hc g.val g.property) unavoidable
  refine ⟨b, ?_⟩
  intro g cg
  obtain ⟨F, cF, agree⟩ := extend_component_field D.bcompact b g cg
  obtain ⟨z, hz, hm⟩ := hb ⟨F, cF⟩
  refine ⟨z, hz, ?_⟩
  change ok z (D.seen F z) at hm
  unfold seen at hm
  rw [← agree false ⟨D.base z, hz⟩, ← agree true ⟨D.base z, hz⟩]
  exact hm

end
end Tame.Ray.Box.ConeTest

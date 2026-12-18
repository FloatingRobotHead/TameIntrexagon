module

public import Tame.Slide

@[expose] public section

/-!
# Straight components under perturbation

A connected set in a line contains the full segment between any two of
its points. Hence the three points of a common straight contact component
would force all three joining segments to lie in the knot. That condition
is closed even if some labels coincide in the limit. This gives a uniform
neighborhood of the limiting configurations on which NoTriple holds.
-/

namespace Tame
open Set Filter Topology
noncomputable section
variable {K : Knot}

theorem segment_of_line_component {C : Set Space} (conn : IsPreconnected C)
    {P V : Space} (nv : V ≠ 0)
    (axis : ∀ X ∈ C, X - P ∈ Submodule.span ℝ {V})
    {X Y : Space} (hx : X ∈ C) (hy : Y ∈ C) : segment ℝ X Y ⊆ C := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  let f (Z : Space) := g (Z - P)
  have cf : Continuous f := g.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have chart (Z) (hz : Z ∈ C) : Z = P + f Z • V := by
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp (axis Z hz)
    have eq : f Z = r := by simp only [f,← e,map_smul,hg,smul_eq_mul,mul_one]
    rw [eq,e]; abel
  rw [segment_eq_image']
  rintro _ ⟨r,hr,rfl⟩
  have covered : f X + r*(f Y - f X) ∈ f '' C := by
    rcases le_total (f X) (f Y) with h|h
    · apply conn.intermediate_value hx hy cf.continuousOn
      constructor <;> nlinarith [hr.1,hr.2]
    · apply conn.intermediate_value hy hx cf.continuousOn
      constructor <;> nlinarith [hr.1,hr.2]
  obtain ⟨Z,hz,e⟩ := covered
  have eq : X + r • (Y - X) = Z := by
    calc
      _ = P + f X • V + r • ((P + f Y • V) - (P + f X • V)) := by
        conv_lhs => rw [chart X hx,chart Y hy]
      _ = P + f Z • V := by rw [e]; module
      _ = Z := (chart Z hz).symm
  change X + r • (Y - X) ∈ C
  rw [eq]
  exact hz

/-- In every triple some pair fails to span a segment entirely in K.
The limiting positions need not be distinct. -/
def SeparatedTriples (K : Knot) (P : Fin 6 → Space) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    ¬ (segment ℝ (P i) (P j) ⊆ range K.curve ∧
       segment ℝ (P i) (P k) ⊆ range K.curve ∧
       segment ℝ (P j) (P k) ⊆ range K.curve)

theorem SeparatedTriples.of_groups {P : Fin 6 → Space} {ι : Type*} (group : Fin 6 → ι)
    (small : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → group i = group j → group i ≠ group k)
    (different : ∀ i j, group i ≠ group j → ¬ segment ℝ (P i) (P j) ⊆ range K.curve) :
    SeparatedTriples K P := by
  rintro i j k ij ik jk ⟨hij,hik,_⟩
  exact different i k (small i j k ij ik jk (by_contra fun h => different i j h hij)) hik

/-- Two labels, even coincident ones, belong to the same straight contact
component exactly when their entire joining segment is on the curve. -/
theorem segment_in_contact_iff (K : Knot) (X Y : Space) :
    segment ℝ X Y ⊆ range K.curve ↔
    Y ∈ connectedComponentIn
      {Z : Space | Z ∈ range K.curve ∧ Z - X ∈ Submodule.span ℝ {Y - X}} X := by
  let L := {Z : Space | Z ∈ range K.curve ∧ Z - X ∈ Submodule.span ℝ {Y - X}}
  constructor
  · intro h
    have sub : segment ℝ X Y ⊆ L := by
      intro Z hz
      refine ⟨h hz,?_⟩
      rw [segment_eq_image'] at hz
      obtain ⟨r,_,rfl⟩ := hz
      exact Submodule.mem_span_singleton.mpr ⟨r,(add_sub_cancel_left _ _).symm⟩
    exact (convex_segment X Y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ X Y) sub (right_mem_segment ℝ X Y)
  · intro hy
    have inc := connectedComponentIn_subset L X
    by_cases e : Y = X
    · have mem := (inc hy).1
      simpa [e] using mem
    have hx : X ∈ connectedComponentIn L X := by
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨Y,hy⟩)
    exact (segment_of_line_component isPreconnected_connectedComponentIn
      (P := X) (sub_ne_zero.mpr e) (fun _ h => (inc h).2) hx hy).trans fun _ h => (inc h).1

theorem SeparatedTriples.of_components {P : Fin 6 → Space} {ι : Type*} (group : Fin 6 → ι)
    (small : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → group i = group j → group i ≠ group k)
    (apart : ∀ i j, group i ≠ group j → P j ∉ connectedComponentIn
      {Z : Space | Z ∈ range K.curve ∧ Z - P i ∈ Submodule.span ℝ {P j - P i}} (P i)) :
    SeparatedTriples K P :=
  of_groups group small fun i j ne h => apart i j ne ((segment_in_contact_iff K _ _).mp h)

theorem isClosed_segment_in_knot (K : Knot) (i j : Fin 6) :
    IsClosed {P : Fin 6 → Space | segment ℝ (P i) (P j) ⊆ range K.curve} := by
  have eq : {P : Fin 6 → Space | segment ℝ (P i) (P j) ⊆ range K.curve} =
      ⋂ r : Icc (0 : ℝ) 1, {P | P i + r.val • (P j - P i) ∈ range K.curve} := by
    ext P
    simp only [mem_setOf_eq,mem_iInter,segment_eq_image']
    constructor
    · exact fun h r => h ⟨r,r.property,rfl⟩
    · rintro h _ ⟨r,hr,rfl⟩
      exact h ⟨r,hr⟩
  rw [eq]
  exact isClosed_iInter fun r => (Ray.knot_compact K).isClosed.preimage
    ((continuous_apply i).add (((continuous_apply j).sub (continuous_apply i)).const_smul r.val))

theorem isOpen_separatedTriples (K : Knot) : IsOpen {P | SeparatedTriples K P} := by
  apply isOpen_iff_mem_nhds.mpr
  intro P hp
  change ∀ᶠ Q in 𝓝 P, SeparatedTriples K Q
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have cl := (isClosed_segment_in_knot K i j).inter
      ((isClosed_segment_in_knot K i k).inter (isClosed_segment_in_knot K j k))
    have ev := cl.isOpen_compl.eventually_mem (x := P) (hp i j k h.1 h.2.1 h.2.2)
    exact ev.mono fun _ hn _ _ _ => hn
  · exact Eventually.of_forall fun _ ij ik jk => (h ⟨ij,ik,jk⟩).elim

namespace Lift.Record
open Model
variable {p : ℝ} {v w : Point} (R : Record K p v w)

theorem noTriple_of_separated (sep : SeparatedTriples K R.P) : R.NoTriple := by
  rintro i j k ij ik jk onAxis ⟨eij,eik⟩
  let L := R.lineSection i j
  let C := connectedComponentIn L (R.P i)
  have inc : C ⊆ L := connectedComponentIn_subset _ _
  have points (r) : R.P r ∈ range K.curve := by
    obtain ⟨m,rfl⟩ := cyclicIndex_bijective.2 r
    exact ⟨R.t m,(R.at_time m).symm⟩
  have hi : R.P i ∈ C := mem_connectedComponentIn ⟨points i,by simp⟩
  have hj : R.P j ∈ C := by
    unfold C L
    rw [eij]
    exact mem_connectedComponentIn ⟨points j,Submodule.subset_span (by simp)⟩
  have hk : R.P k ∈ C := by
    unfold C L
    rw [eik]
    exact mem_connectedComponentIn ⟨points k,onAxis⟩
  have nv : R.P j - R.P i ≠ 0 := sub_ne_zero.mpr (R.injective.ne ij.symm)
  have seg {X Y} (hx : X ∈ C) (hy : Y ∈ C) : segment ℝ X Y ⊆ range K.curve :=
    (segment_of_line_component isPreconnected_connectedComponentIn (P := R.P i) nv
      (fun _ h => (inc h).2) hx hy).trans fun _ h => (inc h).1
  exact sep i j k ij ik jk ⟨seg hi hj,seg hi hk,seg hj hk⟩

end Lift.Record

/-- A common tolerance for all nearby records, even when their model
parameters vary. The compact family consists only of point tuples. -/
theorem uniform_noTriple {S : Set (Fin 6 → Space)} (comp : IsCompact S)
    (sep : ∀ P ∈ S, SeparatedTriples K P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ⦃p : ℝ⦄ ⦃v w : Model.Point⦄ (R : Lift.Record K p v w),
      ∀ P ∈ S, (∀ i, dist (R.P i) (P i) < ε) → R.NoTriple := by
  obtain ⟨ε,he,inc⟩ := comp.exists_thickening_subset_open (isOpen_separatedTriples K)
    (fun P h => sep P h)
  refine ⟨ε,he,?_⟩
  intro p v w R P hp close
  apply R.noTriple_of_separated
  apply inc
  apply Metric.ball_subset_thickening hp ε
  exact (dist_pi_lt_iff he).mpr close

end
end Tame

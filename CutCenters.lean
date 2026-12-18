module

public import PathComponents
public import Mathlib.Topology.Bases

@[expose] public section

/-!
# Countably many points separate a continuum into at least three parts

Three points taken from distinct components determine the cut point.
Any other deletion leaves two of those components intact and joined
through the first cut point. A single countable dense set supplies
the witnesses for every cut.
-/
namespace Tame
open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [LocallyConnectedSpace X] [T1Space X]

private noncomputable abbrev partAt (x a : X) := connectedComponentIn {x}ᶜ a

/-- A component untouched by the second deletion is joined to the
first cut point in the remaining space. -/
private theorem part_rejoins {x y a : X} (ha : a ≠ x) (ne : x ≠ y)
    (away : y ∉ partAt x a) : partAt y a = partAt y x := by
  have pre : IsPreconnected (insert x (partAt x a)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset (puncture_closure ha) subset_closure)
  have sub : insert x (partAt x a) ⊆ {y}ᶜ := by
    apply insert_subset ne
    rintro z hz rfl
    exact away hz
  have mem : a ∈ partAt x a := mem_connectedComponentIn ha
  exact connectedComponentIn_eq
    (pre.subset_connectedComponentIn (mem_insert_of_mem x mem) sub (mem_insert _ _))

private def cuts (a b c : X) : Set X :=
  {x | a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
    partAt x a ≠ partAt x b ∧ partAt x a ≠ partAt x c ∧ partAt x b ≠ partAt x c}

/-- No two points separate the same triple into three different components. -/
private theorem unique_cut (a b c : X) : (cuts a b c).Subsingleton := by
  rintro x ⟨ha,hb,hc,ab,ac,bc⟩ y ⟨_,_,_,ab',ac',bc'⟩
  by_contra ne
  have miss {u v : X} (h : partAt x u ≠ partAt x v) (hu : y ∈ partAt x u) :
      y ∉ partAt x v := fun hv =>
    h ((connectedComponentIn_eq hu).trans (connectedComponentIn_eq hv).symm)
  by_cases h : y ∈ partAt x a
  · exact bc' ((part_rejoins hb ne (miss ab h)).trans (part_rejoins hc ne (miss ac h)).symm)
  have a' := part_rejoins ha ne h
  by_cases k : y ∈ partAt x b
  · exact ac' (a'.trans (part_rejoins hc ne (miss bc k)).symm)
  exact ab' (a'.trans (part_rejoins hb ne k).symm)

/-- Except at countably many points, deleting one point leaves at most
two connected components. The space need only be separable and locally
connected, in addition to preconnectedness and the T1 axiom. -/
theorem countable_cut_centers (X : Type*) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [T1Space X] [SeparableSpace X] :
    ∃ E : Set X, E.Countable ∧ ∀ x ∉ E, ∀ a b c : X, a ≠ x → b ≠ x → c ≠ x →
      connectedComponentIn {x}ᶜ a = connectedComponentIn {x}ᶜ b ∨
      connectedComponentIn {x}ᶜ a = connectedComponentIn {x}ᶜ c ∨
      connectedComponentIn {x}ᶜ b = connectedComponentIn {x}ᶜ c := by
  obtain ⟨D,cd,dense⟩ := exists_countable_dense X
  letI : Countable D := cd.to_subtype
  let E := ⋃ a : D, ⋃ b : D, ⋃ c : D, cuts a.val b.val c.val
  have ec : E.Countable := countable_iUnion fun a => countable_iUnion fun b =>
    countable_iUnion fun c => (unique_cut a.val b.val c.val).countable
  refine ⟨E,ec,?_⟩
  intro x hx a b c ha hb hc
  have pick (z : X) (hz : z ≠ x) : ∃ d : D, d.val ≠ x ∧ partAt x z = partAt x d.val := by
    have op : IsOpen (partAt x z) := isClosed_singleton.isOpen_compl.connectedComponentIn
    obtain ⟨d,hd,hmem⟩ := dense.exists_mem_open op ⟨z,mem_connectedComponentIn hz⟩
    exact ⟨⟨d,hd⟩,connectedComponentIn_subset _ _ hmem,connectedComponentIn_eq hmem⟩
  obtain ⟨u,hu,eu⟩ := pick a ha
  obtain ⟨v,hv,ev⟩ := pick b hb
  obtain ⟨w,hw,ew⟩ := pick c hc
  by_contra! bad
  apply hx
  refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨w,hu,hv,hw,?_⟩⟩⟩
  rw [← eu,← ev,← ew]
  exact bad

/-- The same bound in the topology of the punctured subtype. -/
theorem countable_cut_centers_subtype (X : Type*) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [T1Space X] [SeparableSpace X] :
    ∃ E : Set X, E.Countable ∧ ∀ x ∉ E, ∀ a b c : ↥({x}ᶜ : Set X),
      connectedComponent a = connectedComponent b ∨
      connectedComponent a = connectedComponent c ∨
      connectedComponent b = connectedComponent c := by
  obtain ⟨E,hE,h⟩ := countable_cut_centers X
  refine ⟨E,hE,?_⟩
  intro x hx a b c
  simpa only [connectedComponentIn_eq_image a.property, connectedComponentIn_eq_image b.property,
    connectedComponentIn_eq_image c.property, Subtype.val_injective.image_injective.eq_iff]
    using h x hx a b c a.property b.property c.property

end Tame

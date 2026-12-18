module

public import Mathlib.Topology.Separation.Regular

@[expose] public section

/-!
# Continuation across compact families

The compactness and connectedness arguments of Sections 6 and 8 of
*Inscribed trefoils on tame knots*. Spaces of records may have infinitely
many components. No local connectedness or differentiability is assumed.
-/

namespace Tame.Continuation

open Set

variable {X : Type*} [TopologicalSpace X] {L : Type*} {ι : Type*}

/-- A component inside an open set has a clopen neighborhood inside it. -/
theorem clopen_between [T2Space X] [CompactSpace X] (x : X) {U : Set X}
    (ho : IsOpen U) (hs : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  rw [connectedComponent_eq_iInter_isClopen] at hs
  let F := { s : Set X // IsClopen s ∧ x ∈ s }
  have e := disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr hs)
  obtain ⟨s, h⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun p : F => p.val) (fun p => p.property.1.isClosed) (disjoint_iff_inter_eq_empty.mpr e)
  refine ⟨⋂ p ∈ s, p.val, isClopen_biInter_finset (fun p _ => p.property.1),
    mem_iInter₂.mpr (fun p _ => p.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp h

/-- Boundary bumping in a form usable with no metric. The closed set
C contains an open set U but misses z. Every component of C must meet
the complement of U. -/
theorem component_leaves_open [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    {C U : Set X} (hc : IsClosed C) (hu : IsOpen U) (huc : U ⊆ C)
    (x : C) {z : X} (hz : z ∉ C) :
    ∃ y ∈ connectedComponent x, (y : X) ∉ U := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc.isCompact
  by_contra! h
  obtain ⟨V, hv, hx, hs⟩ := clopen_between x (hu.preimage continuous_subtype_val)
    (fun y hy => h y hy)
  have hclosed : IsClosed ((Subtype.val : C → X) '' V) :=
    (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hopen : IsOpen ((Subtype.val : C → X) '' V) := by
    obtain ⟨W, hw, eq⟩ := isOpen_induced_iff.mp hv.isOpen
    suffices (Subtype.val : C → X) '' V = U ∩ W by rw [this]; exact hu.inter hw
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hs ht, show t ∈ (Subtype.val : C → X) ⁻¹' W from eq.symm ▸ ht⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨y, huc h₁⟩, ?_, rfl⟩
      rw [← eq]
      exact h₂
  have he := (show IsClopen _ from ⟨hclosed, hopen⟩).eq_univ ⟨x.val, x, hx, rfl⟩
  have hmem : z ∈ (Subtype.val : C → X) '' V := he.symm ▸ mem_univ z
  rcases hmem with ⟨t, _, rfl⟩
  exact hz t.property

/-- Two points in the set receive distinct labels. -/
def Varies (f : X → L) (S : Set X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y

/-- If some fiber of f misses the closed set A in a continuum, and f
varies there, a smaller continuum with variation can avoid A. -/
theorem shrink_off_closed [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (f : X → L) (hf : ∀ a, IsClosed {x | f x = a})
    (A : Set X) (hA : IsClosed A) (hv : Varies f univ)
    (hy : ∃ y, ∀ x, f x = f y → x ∉ A) :
    ∃ S : Set X, IsClosed S ∧ IsConnected S ∧ Varies f S ∧ Disjoint S A := by
  obtain ⟨y, hy⟩ := hy
  rcases A.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · exact ⟨univ, isClosed_univ, isConnected_univ, hv, by simp [h]⟩
  obtain ⟨U, V, hu, hv', hs, ht, hd⟩ :=
    normal_separation (hf (f y)) hA (disjoint_left.mpr fun x hx => hy x hx)
  let C := Vᶜ
  have hc : IsClosed C := hv'.isClosed_compl
  have huc : U ⊆ C := fun x hx => disjoint_left.mp hd hx
  let p : C := ⟨y, huc (hs rfl)⟩
  let S := connectedComponent p
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨q, hq, hqu⟩ := component_leaves_open hc hu huc p (z := z) (fun h => h (ht hz))
  have hs' : IsClosed S := isClosed_connectedComponent
  refine ⟨(Subtype.val : C → X) '' S, (hs'.isCompact.image continuous_subtype_val).isClosed,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨q.val, ⟨q, hq, rfl⟩, p.val, ⟨p, mem_connectedComponent, rfl⟩, fun h => hqu (hs h)⟩,
    disjoint_left.mpr ?_⟩
  rintro _ ⟨t, _, rfl⟩ ht'
  exact t.property (ht ht')

section ClosedCover

variable [T2Space X]

/-- A closed-fiber labeling of a continuum that is constant on the connected
subsets of each member of a countable closed saturated cover is constant.
Specializing the labeling to the identity handles the exceptional bases.
Using the fibers as the cover gives Sierpiński's partition theorem. -/
theorem constant_on_saturated_cover [Countable ι] (f : X → L)
    (hf : ∀ a, IsClosed {x | f x = a})
    (F : ι → Set X) (hclosed : ∀ i, IsClosed (F i))
    (hsat : ∀ i x y, f x = f y → x ∈ F i → y ∈ F i)
    (hlocal : ∀ i T, IsConnected T → T ⊆ F i → ¬ Varies f T)
    {S : Set X} (hcomp : IsCompact S) (hconn : IsConnected S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ F i) :
    ¬ Varies f S := by
  classical
  intro hv
  let P := { T : Set X // T ⊆ S ∧ IsCompact T ∧ IsConnected T ∧ Varies f T }
  have step (T : P) (i : ι) : ∃ R : P, R.val ⊆ T.val ∧ Disjoint R.val (F i) := by
    obtain ⟨hts, htc, htk, htv⟩ := T.property
    letI : CompactSpace T.val := isCompact_iff_compactSpace.mp htc
    letI : ConnectedSpace T.val := isConnected_iff_connectedSpace.mp htk
    obtain ⟨z, hz, hzi⟩ : ∃ z ∈ T.val, z ∉ F i := by
      by_contra! h
      exact hlocal i T.val htk h htv
    obtain ⟨x, hx, y, hy, hxy⟩ := htv
    obtain ⟨C, hc, hk, ⟨a, ha, b, hb, hab⟩, hd⟩ :=
      shrink_off_closed (fun t : T.val => f t.val)
        (fun l => (hf l).preimage continuous_subtype_val)
        (Subtype.val ⁻¹' F i) ((hclosed i).preimage continuous_subtype_val)
        ⟨⟨x, hx⟩, mem_univ _, ⟨y, hy⟩, mem_univ _, hxy⟩
        ⟨⟨z, hz⟩, fun t eq h => hzi (hsat i t.val z eq h)⟩
    have sub : Subtype.val '' C ⊆ T.val := by
      rintro _ ⟨t, _, rfl⟩
      exact t.property
    refine ⟨⟨Subtype.val '' C, sub.trans hts, hc.isCompact.image continuous_subtype_val,
        hk.image _ continuous_subtype_val.continuousOn,
        a.val, ⟨a, ha, rfl⟩, b.val, ⟨b, hb, rfl⟩, hab⟩, sub, disjoint_left.mpr ?_⟩
    rintro _ ⟨t, ht, rfl⟩ he
    exact disjoint_left.mp hd ht he
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i, _⟩ := hcover x hx
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let C : ℕ → P := Nat.rec ⟨S, Subset.rfl, hcomp, hconn, hv⟩
    (fun n T => (step T (e n)).choose)
  have hC (n : ℕ) : (C (n+1)).val ⊆ (C n).val ∧ Disjoint (C (n+1)).val (F (e n)) :=
    (step (C n) (e n)).choose_spec
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (C n).val) (fun n => (hC n).1) (fun n => (C n).property.2.2.1.nonempty)
    hcomp (fun n => (C n).property.2.1.isClosed)
  obtain ⟨j, hj⟩ := hcover y ((C 0).property.1 (mem_iInter.mp hy 0))
  obtain ⟨n, rfl⟩ := he j
  exact disjoint_left.mp (hC n).2 (mem_iInter.mp hy (n+1)) hj

/-- Sierpiński's partition theorem in the closed-fiber formulation. -/
theorem constant_of_countable_closed_fibers [Countable L] (f : X → L)
    (hf : ∀ a, IsClosed {x | f x = a}) {S : Set X}
    (hcomp : IsCompact S) (hconn : IsConnected S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have h := constant_on_saturated_cover f hf (fun a => {x | f x = a}) hf
    (fun _ _ _ h₁ h₂ => h₁.symm.trans h₂)
    (by
      rintro i T _ hs ⟨a, ha, b, hb, hne⟩
      exact hne ((show f a = i from hs ha).trans (show f b = i from hs hb).symm))
    hcomp hconn (fun x _ => ⟨f x, rfl⟩)
  by_contra ne
  exact h ⟨x, hx, y, hy, ne⟩

/-- Connected compact subsets of a countable closed cover by totally
disconnected sets are singletons. -/
theorem subsingleton_of_countable_cover [Countable ι]
    (F : ι → Set X) (hclosed : ∀ i, IsClosed (F i))
    (hsmall : ∀ i T, IsConnected T → T ⊆ F i → T.Subsingleton)
    {S : Set X} (hcomp : IsCompact S) (hconn : IsConnected S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ F i) :
    S.Subsingleton := by
  have h := constant_on_saturated_cover id
    (fun a : X => (show IsClosed {a} from isClosed_singleton)) F hclosed
    (fun _ x y h₁ h₂ => (show x = y from h₁) ▸ h₂)
    (by
      rintro i T hT hs ⟨a, ha, b, hb, hne⟩
      exact hne (hsmall i T hT hs ha hb)) hcomp hconn hcover
  intro x hx y hy
  by_contra ne
  exact h ⟨x, hx, y, hy, ne⟩

end ClosedCover


/-- Give every point a tag from an open family containing its component.
Only finitely many tags occur, and the parts bearing a given tag are clopen.
The open family can be indexed by an arbitrary nonempty type. -/
theorem clopen_refinement [T2Space X] [CompactSpace X] [Nonempty ι]
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i))
    (h : ∀ x, ∃ i, connectedComponent x ⊆ U i) :
    ∃ tag : X → ι, (Set.range tag).Finite ∧ (∀ i, IsClopen {x | tag x = i}) ∧
      ∀ x, x ∈ U (tag x) := by
  classical
  choose i hi using h
  choose V hv hx hs using fun x => clopen_between x (ho (i x)) (hi x)
  obtain ⟨s, hcover⟩ := isCompact_univ.elim_finite_subcover V
    (fun x => (hv x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have aux (t : Finset X) : ∃ tag : X → ι, (range tag).Finite ∧
      (∀ j, IsClopen {x | tag x = j}) ∧ ∀ x ∈ ⋃ p ∈ t, V p, x ∈ U (tag x) := by
    induction t using Finset.induction_on with
    | empty =>
      let j := Classical.arbitrary ι
      refine ⟨fun _ => j, (finite_singleton j).subset range_const_subset, ?_, by simp⟩
      intro k
      by_cases h : j = k
      · simpa [h] using (isClopen_univ : IsClopen (univ : Set X))
      · simpa [h] using (isClopen_empty : IsClopen (∅ : Set X))
    | @insert p t _ ih =>
      obtain ⟨tag, hfin, hcl, ht⟩ := ih
      let g := fun x => if x ∈ V p then i p else tag x
      refine ⟨g, (hfin.insert (i p)).subset (range_subset_iff.mpr ?_), ?_, ?_⟩
      · intro x
        by_cases e : x ∈ V p
        · simp [g, e]
        · exact Or.inr (show g x ∈ range tag from ⟨x, by simp [g, e]⟩)
      · intro j
        by_cases e : i p = j
        · have eq : {x | g x = j} = V p ∪ {x | tag x = j} := by
            ext x
            by_cases a : x ∈ V p <;> simp [g, a, e]
          rw [eq]
          exact (hv p).union (hcl j)
        · have eq : {x | g x = j} = {x | tag x = j} \ V p := by
            ext x
            by_cases a : x ∈ V p <;> simp [g, a, e]
          rw [eq]
          exact (hcl j).diff (hv p)
      · intro x hxt
        by_cases e : x ∈ V p
        · simp only [g, if_pos e]
          exact hs p e
        · simp only [g, if_neg e]
          apply ht x
          rcases mem_iUnion₂.mp hxt with ⟨q, hq, hxq⟩
          rcases Finset.mem_insert.mp hq with rfl | hqt
          · exact (e hxq).elim
          · exact mem_iUnion₂.mpr ⟨q, hqt, hxq⟩
  obtain ⟨tag, hfin, hcl, hmem⟩ := aux s
  exact ⟨tag, hfin, hcl, fun x => hmem x (hcover (mem_univ x))⟩


/-- Data on a compact path of tests. The value 'none' denotes an exceptional
collinear record. Here 'sectionSet p' is the inverse image of the plane p
in the parameter space and 'coord' gives the four frame parameters. -/
structure PlaneFamily (X P Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  plane : X → Option P
  closed : ∀ p, IsClosed {x | plane x = p}
  exceptional : ℕ → Set X
  exceptional_closed : ∀ n, IsClosed (exceptional n)
  exceptional_small : ∀ n T, IsConnected T → T ⊆ exceptional n → T.Subsingleton
  covers : ∀ x, plane x = none → ∃ n, x ∈ exceptional n
  sectionSet : P → Set Y
  coord : Fin 4 → X → Y
  cont : ∀ j, Continuous (coord j)
  lies : ∀ x p, plane x = some p → ∀ j, coord j x ∈ sectionSet p

namespace PlaneFamily

variable {P Y : Type*} [TopologicalSpace Y] [Countable P] [T2Space X]

/-- A nondegenerate continuum of records determines one listed plane.
All four parameters stay within their respective components of its section. -/
theorem plane_and_components (B : PlaneFamily X P Y) {S : Set X}
    (hcomp : IsCompact S) (hconn : IsConnected S) (hsize : S.Nontrivial) :
    ∃ p, (∀ x ∈ S, B.plane x = some p) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ j,
        connectedComponentIn (B.sectionSet p) (B.coord j x) =
          connectedComponentIn (B.sectionSet p) (B.coord j y) := by
  obtain ⟨z, hz⟩ := hconn.nonempty
  have he (x) (hx : x ∈ S) : B.plane x = B.plane z :=
    constant_of_countable_closed_fibers B.plane B.closed hcomp hconn hx hz
  cases hp : B.plane z with
  | none =>
    exact (hsize.not_subsingleton (subsingleton_of_countable_cover
      B.exceptional B.exceptional_closed B.exceptional_small hcomp hconn
      (fun x hx => B.covers x ((he x hx).trans hp)))).elim
  | some p =>
    have hplane (x) (hx : x ∈ S) := (he x hx).trans hp
    refine ⟨p, hplane, ?_⟩
    intro x hx y hy j
    have hm : B.coord j '' S ⊆ B.sectionSet p := by
      rintro _ ⟨t, ht, rfl⟩
      exact B.lies t p (hplane t ht) j
    have hpc := hconn.2.image (B.coord j) (B.cont j).continuousOn
    exact connectedComponentIn_eq
      (hpc.subset_connectedComponentIn (mem_image_of_mem _ hx) hm (mem_image_of_mem _ hy))

/-- Labels depending only on the plane and four contact components are
constant along every connected component, including a singleton exception. -/
theorem label_eq [CompactSpace X] (B : PlaneFamily X P Y) (label : X → L)
    (factors : ∀ x y p, B.plane x = some p → B.plane y = some p →
      (∀ j, connectedComponentIn (B.sectionSet p) (B.coord j x) =
        connectedComponentIn (B.sectionSet p) (B.coord j y)) → label x = label y)
    {x y : X} (hy : y ∈ connectedComponent x) : label x = label y := by
  by_cases e : x = y
  · exact congrArg label e
  have hs : (connectedComponent x).Nontrivial := ⟨x, mem_connectedComponent, y, hy, e⟩
  obtain ⟨p, hp, ha⟩ := B.plane_and_components isClosed_connectedComponent.isCompact
    isConnected_connectedComponent hs
  exact factors x y p (hp x mem_connectedComponent) (hp y hy)
    (ha x mem_connectedComponent y hy)

end PlaneFamily

/-- Every finite clopen assignment of a test to each part meets one of
the assigned target sets. In the application the targets are the universal
components on the selected test slices. -/
def Unavoidable (T : ι → Set X) : Prop :=
  ∀ tag : X → ι, (range tag).Finite → (∀ i, IsClopen {x | tag x = i}) →
    ∃ x, x ∈ T (tag x)

/-- Clopen avoidance is exactly the obstruction to finding a single component
meeting every closed target. -/
theorem unavoidable_iff [T2Space X] [CompactSpace X] [Nonempty ι]
    (T : ι → Set X) (hc : ∀ i, IsClosed (T i)) :
    Unavoidable T ↔ ∃ x, ∀ i, ∃ y ∈ connectedComponent x, y ∈ T i := by
  constructor
  · intro h
    by_contra! hn
    have avoid (x : X) : ∃ i, connectedComponent x ⊆ (T i)ᶜ := by
      obtain ⟨i, hi⟩ := hn x
      exact ⟨i, fun y hy => hi y hy⟩
    obtain ⟨tag, hf, ht, hd⟩ := clopen_refinement
      (U := fun i => (T i)ᶜ) (fun i => (hc i).isOpen_compl) avoid
    obtain ⟨x, hx⟩ := h tag hf ht
    exact hd x hx
  · rintro ⟨x, hx⟩ tag _ htag
    obtain ⟨y, hy, ht⟩ := hx (tag x)
    have he : tag y = tag x := (htag (tag x)).connectedComponent_subset
      (show x ∈ {z | tag z = tag x} from rfl) hy
    exact ⟨y, he.symm ▸ ht⟩

/-- Pinning across an arbitrary family of tests. For each nonempty finite
subfamily a compact path space of records carries unavoidable closed targets.
The label on that path is constant on connected components. If each individual
test has a compact set of possible labels, one label works at every test. -/
theorem pin_labels [Nonempty ι] [TopologicalSpace L] [T2Space L]
    (K : ι → Set L) (hK : ∀ i, IsCompact (K i))
    (B : Finset ι → Type*) [∀ s, TopologicalSpace (B s)] [∀ s, CompactSpace (B s)]
    [∀ s, T2Space (B s)] (T : ∀ s : Finset ι, s → Set (B s))
    (hclosed : ∀ s i, IsClosed (T s i))
    (hforce : ∀ s, s.Nonempty → Unavoidable (T s))
    (label : ∀ s, B s → L)
    (hlabel : ∀ s x y, y ∈ connectedComponent x → label s x = label s y)
    (hmem : ∀ s i x, x ∈ T s i → label s x ∈ K i.val) :
    ∃ l, ∀ i, l ∈ K i := by
  classical
  let i₀ := Classical.arbitrary ι
  suffices (K i₀ ∩ ⋂ i, K i).Nonempty by
    obtain ⟨l, _, hl⟩ := this
    exact ⟨l, mem_iInter.mp hl⟩
  apply (hK i₀).inter_iInter_nonempty K (fun i => (hK i).isClosed)
  intro t
  let s := insert i₀ t
  have hi : i₀ ∈ s := Finset.mem_insert_self _ _
  letI : Nonempty (↥s) := ⟨⟨i₀, hi⟩⟩
  obtain ⟨x, hx⟩ := (unavoidable_iff (T s) (hclosed s)).mp (hforce s ⟨i₀, hi⟩)
  have allK (i : ι) (h : i ∈ s) : label s x ∈ K i := by
    obtain ⟨y, hy, hty⟩ := hx ⟨i, h⟩
    rw [hlabel s x y hy]
    exact hmem s ⟨i, h⟩ y hty
  exact ⟨label s x, allK i₀ hi, mem_iInter₂.mpr (fun i h => allK i (Finset.mem_insert_of_mem h))⟩


/-- Finitely many tests force any open neighborhood of the common labels.
One may include any prescribed finite list of additional test indices. -/
theorem finite_capture [Nonempty ι] [TopologicalSpace L] [T2Space L]
    (K : ι → Set L) (hK : ∀ i, IsCompact (K i))
    {V : Set L} (ho : IsOpen V) (h : (⋂ i, K i) ⊆ V) (extra : Finset ι) :
    ∃ s : Finset ι, s.Nonempty ∧ extra ⊆ s ∧ (⋂ i ∈ s, K i) ⊆ V := by
  classical
  let i₀ := Classical.arbitrary ι
  have hc : IsCompact (K i₀ ∩ Vᶜ) := (hK i₀).inter_right ho.isClosed_compl
  have he : (K i₀ ∩ Vᶜ) ∩ (⋂ i, K i) = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ hx ht => hx.2 (h ht))
  obtain ⟨t, ht⟩ := hc.elim_finite_subfamily_closed K (fun i => (hK i).isClosed) (disjoint_iff_inter_eq_empty.mpr he)
  refine ⟨insert i₀ (extra ∪ t), ⟨i₀, Finset.mem_insert_self _ _⟩,
    fun a ha => Finset.mem_insert_of_mem (Finset.mem_union_left _ ha), ?_⟩
  intro x hx
  by_contra hn
  exact disjoint_left.mp ht
    ⟨mem_iInter₂.mp hx i₀ (Finset.mem_insert_self _ _), hn⟩
    (mem_iInter₂.mpr fun a ha => mem_iInter₂.mp hx a
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)))

/-- The clopen assignment for the clipping construction at the end of Section 8.

The ordinary tags (left) indicate a test whose universal set is missed.
The special tags (right) send each entire box trace to its designated test.
The part assigned a special tag can meet that test only inside its box.
Different boxes may use the same test. This is a statement about the original
compact path, before any normal displacements are applied. -/
theorem assign_boxes [T2Space X] [CompactSpace X] [Nonempty ι]
    {β : Type*} [Finite β]
    (K : ι → Set L) (box : β → Set L) (test : β → ι)
    (hdis : ∀ b c, b ≠ c → Disjoint (box b) (box c))
    (hcapture : (⋂ i, K i) ⊆ ⋃ b, box b)
    (label : X → L)
    (hlabel : ∀ x y, y ∈ connectedComponent x → label x = label y)
    (slice T : ι → Set X)
    (hmem : ∀ i x, x ∈ T i → label x ∈ K i)
    (ht : ∀ i, IsClosed (T i))
    (hinside : ∀ b, IsClosed (slice (test b) ∩ label ⁻¹' box b))
    (houtside : ∀ b, IsClosed (slice (test b) \ label ⁻¹' box b)) :
    ∃ tag : X → ι ⊕ β, (range tag).Finite ∧ (∀ j, IsClopen {x | tag x = j}) ∧
      (∀ x i, tag x = Sum.inl i → x ∉ T i) ∧
      (∀ x b, tag x = Sum.inr b → x ∈ slice (test b) → label x ∈ box b) ∧
      (∀ x b, x ∈ slice (test b) → label x ∈ box b → tag x = Sum.inr b) := by
  classical
  let Q := fun b => slice (test b) ∩ label ⁻¹' box b
  let U : ι ⊕ β → Set X := Sum.elim
    (fun i => (T i ∪ ⋃ b, Q b)ᶜ)
    (fun b => ((slice (test b) \ label ⁻¹' box b) ∪ ⋃ c : {c // c ≠ b}, Q c.val)ᶜ)
  have ho : ∀ j, IsOpen (U j) := by
    rintro (i|b)
    · exact ((ht i).union (isClosed_iUnion_of_finite hinside)).isOpen_compl
    · exact ((houtside b).union (isClosed_iUnion_of_finite
        (s := fun c : {c // c ≠ b} => Q c.val) (fun c => hinside c.val))).isOpen_compl
  have hcomp (x : X) : ∃ j, connectedComponent x ⊆ U j := by
    by_cases h : ∃ b, label x ∈ box b
    · obtain ⟨b, hb⟩ := h
      refine ⟨Sum.inr b, ?_⟩
      intro y hy hbad
      have hby : label y ∈ box b := (hlabel x y hy) ▸ hb
      rcases hbad with hbad | hbad
      · exact hbad.2 hby
      · obtain ⟨c, hc⟩ := mem_iUnion.mp hbad
        exact disjoint_left.mp (hdis c.val b c.property) hc.2 hby
    · obtain ⟨i, hi⟩ : ∃ i, label x ∉ K i := by
        by_contra! h'
        exact h (mem_iUnion.mp (hcapture (mem_iInter.mpr h')))
      refine ⟨Sum.inl i, ?_⟩
      intro y hy hbad
      rcases hbad with hbad | hbad
      · exact hi ((hlabel x y hy).symm ▸ hmem i y hbad)
      · obtain ⟨b, hb⟩ := mem_iUnion.mp hbad
        exact h ⟨b, (hlabel x y hy).symm ▸ (show label y ∈ box b from hb.2)⟩
  obtain ⟨tag, hfin, hcl, htag⟩ := clopen_refinement ho hcomp
  refine ⟨tag, hfin, hcl, ?_, ?_, ?_⟩
  · intro x i he hx
    have h := htag x
    rw [he] at h
    exact h (Or.inl hx)
  · intro x b he hx
    have h := htag x
    rw [he] at h
    by_contra hn
    exact h (Or.inl ⟨hx, hn⟩)
  · intro x b hx hb
    have h := htag x
    cases he : tag x with
    | inl i =>
      rw [he] at h
      exact (h (Or.inr (mem_iUnion.mpr ⟨b, hx, hb⟩))).elim
    | inr c =>
      by_cases hc : b = c
      · rw [hc]
      · rw [he] at h
        exact (h (Or.inr (mem_iUnion.mpr ⟨⟨b, hc⟩, hx, hb⟩))).elim

end Tame.Continuation

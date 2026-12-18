module

public import GridSlices

@[expose] public section
namespace Tame
open Set Topology TopologicalSpace
variable {B ι Y : Type*} [MetricSpace B] [SecondCountableTopology B]
    [TopologicalSpace Y] [T2Space Y] [Countable ι]

/-!
# A compact family with simultaneous local freedom of the projections

Remove every open part that admits a countable cover by compact sets
whose image under one of the maps has empty interior. A countable basis
keeps the removed part countably covered. If anything remains, each map
is open at every point of a single dense set, relative to the remaining
compact set. The map witnessing thinness may vary between cover pieces.
-/

omit [T2Space Y] [Countable ι] in
theorem compact_projection_kernel (S : Set B) (f : ι → B → Y) (hc : IsCompact S) :
    (∃ C : Set (Set B), C.Countable ∧
      (∀ A ∈ C, A ⊆ S ∧ IsCompact A ∧ ∃ i, interior (f i '' A) = ∅) ∧ S ⊆ ⋃₀ C) ∨
    ∃ K ⊆ S, IsCompact K ∧ K.Nonempty ∧
      ∀ W : Set B, IsOpen W → (W ∩ K).Nonempty → ∀ i, (interior (f i '' (W ∩ K))).Nonempty := by
  classical
  let thin (A : Set B) := A ⊆ S ∧ IsCompact A ∧ ∃ i, interior (f i '' A) = ∅
  let good (U : Set B) := ∃ C : Set (Set B), C.Countable ∧
    (∀ A ∈ C, thin A) ∧ U ∩ S ⊆ ⋃₀ C
  let L := {U ∈ countableBasis B | good U}
  letI : Countable L := ((countable_countableBasis B).mono
    (show L ⊆ countableBasis B from fun _ hu => hu.1)).to_subtype
  have localC (U : L) : good U.val := U.property.2
  unfold good at localC
  choose sets small valid covers using localC
  let C := ⋃ U, sets U
  let V := ⋃ U : L, U.val
  have cnt : C.Countable := countable_iUnion small
  have ok : ∀ A ∈ C, thin A := by
    intro A hA
    obtain ⟨U,hU⟩ := mem_iUnion.mp hA
    exact valid U A hU
  have removed : V ∩ S ⊆ ⋃₀ C := by
    intro x hx
    obtain ⟨U,hU⟩ := mem_iUnion.mp hx.1
    obtain ⟨A,ha,hx⟩ := mem_sUnion.mp (covers U ⟨hU,hx.2⟩)
    exact mem_sUnion.mpr ⟨A,mem_iUnion.mpr ⟨U,ha⟩,hx⟩
  let K := S ∩ Vᶜ
  have op : IsOpen V := isOpen_iUnion fun U => isOpen_of_mem_countableBasis U.property.1
  have kc : IsCompact K := hc.inter_right op.isClosed_compl
  by_cases kn : K.Nonempty
  · right
    refine ⟨K,inter_subset_left,kc,kn,?_⟩
    rintro W ow ⟨x,hx,hk⟩ i
    obtain ⟨U,hU,xU,sub⟩ := (isBasis_countableBasis B).exists_closure_subset (ow.mem_nhds hx)
    by_contra bad
    let A := closure U ∩ K
    have ta : thin A := by
      refine ⟨fun _ hz => hz.2.1,kc.inter_left isClosed_closure,i,?_⟩
      apply not_nonempty_iff_eq_empty.mp
      intro h
      exact bad (h.mono (interior_mono (image_mono (show A ⊆ W ∩ K from fun _ h => ⟨sub h.1,h.2⟩))))
    have g : good U := by
      refine ⟨insert A C,cnt.insert A,?_,?_⟩
      · intro Z hz
        rcases mem_insert_iff.mp hz with rfl|hz
        · exact ta
        exact ok Z hz
      rw [sUnion_insert]
      intro z hz
      by_cases h : z ∈ V
      · exact Or.inr (removed ⟨h,hz.2⟩)
      exact Or.inl ⟨subset_closure hz.1,hz.2,h⟩
    exact hk.2 (mem_iUnion.mpr ⟨⟨U,hU,g⟩,xU⟩)
  · left
    refine ⟨C,cnt,ok,?_⟩
    intro x hx
    exact removed ⟨by_contra (fun h => kn ⟨x,hx,h⟩),hx⟩

theorem dense_open_projections (K : Set B) (f : ι → B → Y)
    (kc : IsCompact K) (cf : ∀ i, Continuous (f i))
    (project : ∀ W : Set B, IsOpen W → (W ∩ K).Nonempty → ∀ i,
      (interior (f i '' (W ∩ K))).Nonempty) :
    Dense {x : K | ∀ i : ι, ∀ U ∈ 𝓝 (x.val : B), f i x.val ∈ interior (f i '' (U ∩ K))} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp kc
  letI : Countable (countableBasis B) := (countable_countableBasis B).to_subtype
  let J := ι × ↥(countableBasis B)
  let P (j : J) := f j.1 '' (closure j.2.val ∩ K)
  let D (j : J) := {x : K | f j.1 x.val ∉ frontier (P j)}
  have cp (j : J) : IsClosed (P j) :=
    ((kc.inter_left isClosed_closure).image (cf j.1)).isClosed
  have op (j : J) : IsOpen (D j) :=
    isClosed_frontier.isOpen_compl.preimage ((cf j.1).comp continuous_subtype_val)
  have de (j : J) : Dense (D j) := by
    apply dense_iff_inter_open.mpr
    intro A oA nA
    obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp oA
    obtain ⟨x,hx⟩ := nA
    have h := project W ow ⟨x.val,hx,x.property⟩ j.1
    by_contra miss
    have sub : f j.1 '' (W ∩ K) ⊆ frontier (P j) := by
      rintro _ ⟨z,hz,rfl⟩
      by_contra out
      exact miss ⟨⟨z,hz.2⟩,hz.1,out⟩
    exact h.ne_empty (eq_empty_of_subset_empty
      ((interior_mono sub).trans (interior_frontier (cp j)).subset))
  apply (dense_iInter_of_isOpen op de).mono
  intro x hx i U hU
  obtain ⟨W,hw,xw,sub⟩ := (isBasis_countableBasis B).exists_closure_subset hU
  let j : J := (i,⟨W,hw⟩)
  have ins : f i x.val ∈ interior (P j) := by
    by_contra miss
    apply mem_iInter.mp hx j
    exact ⟨subset_closure (mem_image_of_mem (f i) (show x.val ∈ closure W ∩ K from
      ⟨subset_closure xw,x.property⟩)),miss⟩
  exact interior_mono (image_mono (show closure W ∩ K ⊆ U ∩ K from
    fun _ h => ⟨sub h.1,h.2⟩)) ins

theorem projection_kernel (S : Set B) (f : ι → B → Y) (hc : IsCompact S)
    (cf : ∀ i, Continuous (f i)) :
    (∃ C : Set (Set B), C.Countable ∧
      (∀ A ∈ C, A ⊆ S ∧ IsCompact A ∧ ∃ i, interior (f i '' A) = ∅) ∧ S ⊆ ⋃₀ C) ∨
    ∃ K ⊆ S, IsCompact K ∧ K.Nonempty ∧
      Dense {x : K | ∀ i : ι, ∀ U ∈ 𝓝 (x.val : B), f i x.val ∈ interior (f i '' (U ∩ K))} := by
  rcases compact_projection_kernel S f hc with c|⟨K,ks,kc,kn,project⟩
  · exact Or.inl c
  exact Or.inr ⟨K,ks,kc,kn,dense_open_projections K f kc cf project⟩

end Tame

module

public import Tame.Continuation
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

/-!
# Zero-dimensional sets of frame parameters

A connected subset maps into one point of a totally disconnected image.
Once its fiber is totally disconnected as well, the subset is a singleton
if nonempty. On compact Hausdorff spaces this gives the finite clopen
partitions used to choose levels in Section 5.

The countable cover step for the exceptional bases follows by applying
the connected-cover lemma to closures of connected subsets.
-/
namespace Tame.Continuation
open Set

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fiber argument also works on a restricted piece of the frame space. -/
theorem isTotallyDisconnected_of_image_fibers {S : Set X} {f : X → Y}
    (hf : ContinuousOn f S) (himage : IsTotallyDisconnected (f '' S))
    (hfib : ∀ y ∈ f '' S, IsTotallyDisconnected (S ∩ f ⁻¹' {y})) :
    IsTotallyDisconnected S := by
  intro T hTS hT x hx z hz
  have hpoint := himage (f '' T) (image_mono hTS) (hT.image f (hf.mono hTS))
  have hsub : T ⊆ S ∩ f ⁻¹' {f x} := fun t ht =>
    ⟨hTS ht, hpoint (mem_image_of_mem f ht) (mem_image_of_mem f hx)⟩
  exact hfib (f x) (mem_image_of_mem f (hTS hx)) T hsub hT hx hz

/-- The projection need only have totally disconnected image, even when
the target itself is connected. -/
theorem totallyDisconnectedSpace_of_range_fibers {f : X → Y}
    (hf : Continuous f) (himage : IsTotallyDisconnected (range f))
    (hfib : ∀ y ∈ range f, IsTotallyDisconnected (f ⁻¹' {y})) :
    TotallyDisconnectedSpace X := by
  constructor
  apply isTotallyDisconnected_of_image_fibers hf.continuousOn
  · rwa [image_univ]
  · simpa only [image_univ, univ_inter] using hfib

/-- Any open cover admits a finite disjoint clopen refinement. The parts
are the nonempty fibers of the tag map. -/
theorem clopen_refinement_of_range_fibers [CompactSpace X] [T2Space X]
    {f : X → Y} (hf : Continuous f) (himage : IsTotallyDisconnected (range f))
    (hfib : ∀ y ∈ range f, IsTotallyDisconnected (f ⁻¹' {y}))
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ tag : X → ι, (range tag).Finite ∧ (∀ i, IsClopen {x | tag x = i}) ∧
      ∀ x, x ∈ U (tag x) := by
  letI := totallyDisconnectedSpace_of_range_fibers hf himage hfib
  rcases isEmpty_or_nonempty ι with hi | hi
  · choose tag htag using hcover
    exact ⟨tag, Set.toFinite _, fun i => isEmptyElim i, htag⟩
  apply clopen_refinement ho
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨i, by rwa [connectedComponent_eq_singleton, singleton_subset_iff]⟩

/-- In a compact piece, even a countable cover by closed totally disconnected
sets suffices. The cover members may overlap. -/
theorem isTotallyDisconnected_of_countable_cover [T2Space X] [Countable ι]
    {S : Set X} (hS : IsCompact S) (F : ι → Set X)
    (hclosed : ∀ i, IsClosed (F i)) (hsmall : ∀ i, IsTotallyDisconnected (F i))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ F i) : IsTotallyDisconnected S := by
  intro T hTS hT x hx y hy
  have hsub : closure T ⊆ S := closure_minimal hTS hS.isClosed
  have hconn : IsConnected T := ⟨⟨x, hx⟩, hT⟩
  have h := subsingleton_of_countable_cover F hclosed
    (fun i A hA hAF => hsmall i A hAF hA.isPreconnected)
    (hS.of_isClosed_subset isClosed_closure hsub) hconn.closure
    (fun t ht => hcover t (hsub ht))
  exact h (subset_closure hx) (subset_closure hy)

/-- The exceptional-base lemma for compact Hausdorff spaces, in particular
for compact metric spaces. -/
theorem totallyDisconnectedSpace_of_countable_compact_cover
    [CompactSpace X] [T2Space X] [Countable ι] (F : ι → Set X)
    (hcompact : ∀ i, IsCompact (F i)) (hsmall : ∀ i, IsTotallyDisconnected (F i))
    (hcover : ⋃ i, F i = univ) : TotallyDisconnectedSpace X := by
  constructor
  exact isTotallyDisconnected_of_countable_cover isCompact_univ F
    (fun i => (hcompact i).isClosed) hsmall (fun x hx => mem_iUnion.mp (hcover.symm ▸ hx))

end Tame.Continuation

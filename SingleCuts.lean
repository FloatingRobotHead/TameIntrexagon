module

public import RearMany

@[expose] public section

/-!
# Avoidance on individual coordinate levels

Each weighted level misses the prescribed sets of rear data. It also
misses the cuts for every compact piece, so its intersection with that
piece is totally disconnected. The second weight can therefore be
chosen to avoid all the intersections left by the first.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ} {ι J κ : Type*} [Countable ι] [Countable J] [Countable κ]

namespace Rear

set_option maxHeartbeats 900000 in
/-- Add the prescribed sets of keys to the cover of bad rear data before
choosing the multiplier. No injectivity is needed on their preimages. -/
theorem miss_many_extra (k : Bool) (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {L : J → ℝ} (hL : ∀ n, 0 < L n)
    (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ IsTotallyDisconnected (S j) ∧
      ∀ x ∈ S j, GoodRear K hw hs x)
    (A : κ → Set Data) (extra : ∀ j, IsCompact (A j) ∧ IsTotallyDisconnected (A j)) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ n x, growth K hw hs x k * C x = L n →
        GoodRear K hw hs x ∧ (∀ j, x ∉ S j) ∧ ∀ j, key K hw hs x ∉ A j := by
  let B := range (key K hw hs (τ := τ))
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range (key_cont K hw hs))
  let π : FrameBase τ → B := rangeFactorization (key K hw hs)
  have cp : Continuous π := (key_cont K hw hs).subtype_mk _
  let F (j : ι × Bool) := S j.1 ∩ half τ j.2
  have cf (j) : IsCompact (F j) := (small j.1).1.inter_right (closedHalf τ j.2)
  have df (j) : IsTotallyDisconnected (π '' F j) := by
    letI : CompactSpace (F j) := isCompact_iff_compactSpace.mp (cf j)
    let f : F j → B := fun x => π x.val
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (recover K hw hs ht j.2 x.property.2 y.property.2
        ((small j.1).2.2 x.val x.property.1) (congrArg Subtype.val e))
    have c : Continuous f := cp.comp continuous_subtype_val
    have im : π '' F j = range f := by
      ext z
      exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩
    rw [im,(c.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
      totallyDisconnectedSpace_subtype_iff]
    exact fun _ sub => (small j.1).2.1 _ (sub.trans inter_subset_left)
  obtain ⟨E₀,ce₀,good₀,cover⟩ := bad_cover K hw hs ht
  let E := E₀ ∪ range A
  have ce : E.Countable := ce₀.union (countable_range A)
  have good : ∀ V ∈ E, IsCompact V ∧ IsTotallyDisconnected V := by
    rintro V (h | ⟨j,rfl⟩)
    · exact good₀ V h
    exact extra j
  letI : Countable E := ce.to_subtype
  let D : E ⊕ (ι × Bool) → Set B := Sum.elim
    (fun e : E => Subtype.val ⁻¹' e.val) (fun j => π '' F j)
  have size (i) : IsCompact (D i) ∧ IsTotallyDisconnected (D i) := by
    cases i with
    | inr j => exact ⟨(cf j).image cp,df j⟩
    | inl e =>
      obtain ⟨compact,thin⟩ := good _ e.property
      refine ⟨(compact.isClosed.preimage continuous_subtype_val).isCompact,?_⟩
      apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn Subtype.val_injective
      exact fun _ sub => thin _ (sub.trans (image_preimage_subset _ _))
  obtain ⟨f,bound,avoid⟩ := many_weights (fun x : B => readGap k x.val)
    ((readGap_cont k).comp continuous_subtype_val) hL D (fun i => (size i).1) (fun i => (size i).2)
  refine ⟨f ∘ π,f.continuous.comp cp,?_,fun x => bound (π x),?_⟩
  · intro d u
    exact congrArg f (show π (topEdge d,u) = π (bottom d,u) from Subtype.ext (key_seam K hw hs d u))
  intro n x hit
  have eq : readGap k (π x).val * f (π x) = L n := by
    change readGap k (key K hw hs x) * f (π x) = L n
    rw [readGap_key]
    exact hit
  constructor
  · by_contra h
    obtain ⟨V,hV,hx⟩ := mem_sUnion.mp (cover x h)
    exact avoid n (.inl ⟨V,Or.inl hV⟩) (π x) hx eq
  refine ⟨?_, fun j hx => avoid n (.inl ⟨A j, Or.inr (mem_range_self j)⟩) (π x) hx eq⟩
  intro j hx
  have ex : ∃ k, x ∈ half τ k := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨k,hk⟩ := ex
  exact avoid n (.inr (j,k)) (π x) ⟨x,⟨hx,hk⟩,rfl⟩ eq

end Rear

/-- Choose both weights once for the whole countable family of level pairs.
Each individual level has good rear data and cuts every piece in a totally
disconnected set. At a simultaneous hit the frame lies outside all pieces. -/
theorem avoid_pair_slices (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {L : J → Bool → ℝ} (hL : ∀ n i, 0 < L n i) (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ RearCuttable K hw hs (S j))
    (D : κ → Set Rear.Data)
    (extra : ∀ j, IsCompact (D j) ∧ IsTotallyDisconnected (D j)) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) →
        GoodRear K hw hs x ∧ ∀ j, x ∉ S j) ∧
      (∀ n i x, growth K hw hs x i * C i x = L n i →
        GoodRear K hw hs x ∧ ∀ j, Rear.key K hw hs x ∉ D j) ∧
      ∀ n i j, IsTotallyDisconnected
        (S j ∩ {x | growth K hw hs x i * C i x = L n i}) := by
  choose F smallF thin using fun j => (small j).2
  let R (p : ι × ℕ) := F p.1 p.2
  have smallR (p) : IsCompact (R p) ∧ IsTotallyDisconnected (R p) ∧
      ∀ x ∈ R p, GoodRear K hw hs x := smallF p.1 p.2
  obtain ⟨f,cf,sf,bf,off⟩ := Rear.miss_many_extra K true ht hw hs
    (L := fun n => L n true) (fun n => hL n true) R smallR D extra
  let E (p : J × ι) := S p.2 ∩ {x | growth K hw hs x true * f x = L p.1 true}
  have smallE (p) : IsCompact (E p) ∧ IsTotallyDisconnected (E p) ∧
      ∀ x ∈ E p, GoodRear K hw hs x := by
    refine ⟨(small p.2).1.inter_right (isClosed_eq ((growth_continuous K hw hs true).mul cf)
      continuous_const),thin p.2 (E p) inter_subset_left ?_,fun x h => (off p.1 x h.2).1⟩
    exact fun n x h => (off p.1 x h.2).2.1 (p.2,n)
  let T := Sum.elim R E
  have smallT (j) : IsCompact (T j) ∧ IsTotallyDisconnected (T j) ∧
      ∀ x ∈ T j, GoodRear K hw hs x := by
    cases j with
    | inl j => exact smallR j
    | inr p => exact smallE p
  obtain ⟨g,cg,sg,bg,avoid⟩ := Rear.miss_many_extra K false ht hw hs
    (L := fun n => L n false) (fun n => hL n false) T smallT D extra
  refine ⟨fun i => if i then f else g,?_,?_,?_,?_,?_,?_⟩
  · intro i; cases i; exact cg; exact cf
  · intro i; cases i; exact sg; exact sf
  · intro i; cases i; exact bg; exact bf
  · intro n x eq
    exact ⟨(off n x (eq true)).1,fun j h => (avoid n x (eq false)).2.1 (.inr (n,j)) ⟨h,eq true⟩⟩
  · intro n i x eq
    cases i
    · exact ⟨(avoid n x eq).1,(avoid n x eq).2.2⟩
    exact ⟨(off n x eq).1,(off n x eq).2.2⟩
  intro n i j
  cases i
  · apply thin j _ inter_subset_left
    exact fun m x h => (avoid n x h.2).2.1 (.inl (j,m))
  exact (smallE (n,j)).2.1

end
end Tame.Ray.Box

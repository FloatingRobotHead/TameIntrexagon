module

public import RearBad

@[expose] public section

/-!
# Simultaneous avoidance of collinear listed lines and cuttable sets

The rear weight eliminates the bad line codes and all compact cuts in
a single use of Baire's theorem. Its noncollinear and collinear tests
are expressed in the same compact space. The front weight then handles
the remaining compact totally disconnected sets.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ} {ι : Type*} [Countable ι]

namespace Rear
set_option maxHeartbeats 900000 in
theorem miss_rear (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) {L : ℝ} (hL : 0 < L)
    (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ IsTotallyDisconnected (S j) ∧
      ∀ x ∈ S j, GoodRear K hw hs x) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x true * C x = L → GoodRear K hw hs x ∧ ∀ j, x ∉ S j := by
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
  obtain ⟨E,ce,good,cover⟩ := bad_cover K hw hs ht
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
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun x : B => x.val.2.2.2.2)
    continuous_subtype_val.snd.snd.snd.snd hL D (fun i => (size i).1) (fun i => (size i).2)
  refine ⟨f ∘ π,f.continuous.comp cp,?_,fun x => bound (π x),?_⟩
  · intro d u
    exact congrArg f (show π (topEdge d,u) = π (bottom d,u) from Subtype.ext (key_seam K hw hs d u))
  intro x hit
  constructor
  · by_contra h
    obtain ⟨V,hV,hx⟩ := mem_sUnion.mp (cover x h)
    exact avoid (.inl ⟨V,hV⟩) (π x) hx hit
  intro j hx
  have ex : ∃ k, x ∈ half τ k := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨k,hk⟩ := ex
  exact avoid (.inr (j,k)) (π x) ⟨x,⟨hx,hk⟩,rfl⟩ hit

end Rear

theorem avoid_pair_levels (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {L : Bool → ℝ} (hL : ∀ i, 0 < L i) (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ RearCuttable K hw hs (S j)) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, (∀ i, growth K hw hs x i * C i x = L i) →
        GoodRear K hw hs x ∧ ∀ j, x ∉ S j := by
  choose F smallF thin using fun j => (small j).2
  obtain ⟨f,cf,sf,bf,off⟩ := Rear.miss_rear K ht hw hs (hL true)
    (fun p : ι × ℕ => F p.1 p.2) (fun p => smallF _ _)
  let E (j) := S j ∩ {x | growth K hw hs x true * f x = L true}
  have good (j) : IsCompact (E j) ∧ IsTotallyDisconnected (E j) := by
    refine ⟨(small j).1.inter_right (isClosed_eq ((growth_continuous K hw hs true).mul cf)
      continuous_const),thin j (E j) inter_subset_left ?_⟩
    exact fun n x h => (off x h.2).2 (j,n)
  obtain ⟨g,cg,sg,bg,avoid⟩ := miss_frames K ht hw hs false (hL false) E good
  refine ⟨fun i => if i then f else g,?_,?_,?_,fun x eq =>
    ⟨(off x (eq true)).1, fun j h => avoid x (eq false) j ⟨h,eq true⟩⟩⟩
  · intro i; cases i; exact cg; exact cf
  · intro i; cases i; exact sg; exact sf
  · intro i; cases i; exact bg; exact bf

theorem avoid_pair_grid (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {L : ℝ} (hL : 0 < L) (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ RearCuttable K hw hs (S j)) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, (∀ i, growth K hw hs x i * C i x = L) →
        GoodRear K hw hs x ∧ ∀ j, x ∉ S j := by
  exact avoid_pair_levels K ht hw hs (L := fun _ => L) (fun _ => hL) S small

end
end Tame.Ray.Box

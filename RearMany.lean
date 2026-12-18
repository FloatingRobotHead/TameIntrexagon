module

public import RearAvoid

@[expose] public section

/-!
# A single pair of multipliers for countably many pairs of tests

Both multipliers are continuous functions of the same key on the same
trimmed box. The rear avoids the countable list and all the cuts at every
prescribed rear level. Its level subsets in the compact pieces can therefore
be added to a single countable list of compact totally disconnected sets.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ} {ι J : Type*} [Countable ι] [Countable J]

namespace Rear

theorem many_weights {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (g : B → ℝ) (hg : Continuous g) {L : J → ℝ} (hL : ∀ n, 0 < L n)
    (S : ι → Set B) (hc : ∀ i, IsCompact (S i)) (hd : ∀ i, IsTotallyDisconnected (S i)) :
    ∃ f : C(B, ℝ), (∀ x, f x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ n i x, x ∈ S i → g x * f x ≠ L n := by
  let U (n : J) (i : ι) := {f : C(B, ℝ) | ∀ x ∈ S i, g x * f x ≠ L n}
  have dense : Dense (⋂ p : J × ι, U p.1 p.2) := by
    exact dense_iInter_of_isOpen (f := fun p : J × ι => U p.1 p.2) (fun p : J × ι => open_avoid_level g hg (L := L p.1) (hc p.2))
      (fun p => dense_avoid_level g hg (hL p.1) (hc p.2) (hd p.2))
  obtain ⟨f,near,avoids⟩ := Metric.dense_iff.mp dense (ContinuousMap.const B 1)
    (1/4) (by norm_num)
  refine ⟨f,fun x => ?_,fun n i => mem_iInter.mp avoids (n,i)⟩
  have h : dist (f x) (1:ℝ) < 1/4 :=
    (ContinuousMap.dist_lt_iff (f := f) (g := ContinuousMap.const B 1)
      (by norm_num : (0:ℝ) < 1/4)).mp near x
  rw [Real.dist_eq,abs_lt] at h
  constructor <;> linarith

def readGap (i : Bool) (d : Data) : ℝ :=
  if i then d.2.2.2.2 else d.2.2.1.2

theorem readGap_cont (i : Bool) : Continuous (readGap i) := by
  cases i
  · exact continuous_snd.snd.fst.snd
  · exact continuous_snd.snd.snd.snd

theorem readGap_key (i : Bool) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    readGap i (key K hw hs x) = growth K hw hs x i := by
  cases i <;> rfl

set_option maxHeartbeats 900000 in
theorem miss_many (k : Bool) (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) {L : J → ℝ} (hL : ∀ n, 0 < L n)
    (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ IsTotallyDisconnected (S j) ∧
      ∀ x ∈ S j, GoodRear K hw hs x) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ n x, growth K hw hs x k * C x = L n → GoodRear K hw hs x ∧ ∀ j, x ∉ S j := by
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
    exact avoid n (.inl ⟨V,hV⟩) (π x) hx eq
  intro j hx
  have ex : ∃ k, x ∈ half τ k := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨k,hk⟩ := ex
  exact avoid n (.inr (j,k)) (π x) ⟨x,⟨hx,hk⟩,rfl⟩ eq

end Rear


theorem avoid_pair_many (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {L : J → Bool → ℝ} (hL : ∀ n i, 0 < L n i) (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ RearCuttable K hw hs (S j)) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) →
        GoodRear K hw hs x ∧ ∀ j, x ∉ S j := by
  choose F smallF thin using fun j => (small j).2
  obtain ⟨f,cf,sf,bf,off⟩ := Rear.miss_many K true ht hw hs
    (L := fun n => L n true) (fun n => hL n true)
    (fun p : ι × ℕ => F p.1 p.2) (fun p => smallF _ _)
  let E (p : J × ι) := S p.2 ∩ {x | growth K hw hs x true * f x = L p.1 true}
  have good (p) : IsCompact (E p) ∧ IsTotallyDisconnected (E p) ∧
      ∀ x ∈ E p, GoodRear K hw hs x := by
    refine ⟨(small p.2).1.inter_right (isClosed_eq ((growth_continuous K hw hs true).mul cf)
      continuous_const),thin p.2 (E p) inter_subset_left ?_,fun x h => (off p.1 x h.2).1⟩
    exact fun n x h => (off p.1 x h.2).2 (p.2,n)
  obtain ⟨g,cg,sg,bg,avoid⟩ := Rear.miss_many K false ht hw hs
    (L := fun n => L n false) (fun n => hL n false) E good
  refine ⟨fun i => if i then f else g,?_,?_,?_,fun n x eq =>
    ⟨(off n x (eq true)).1, fun j h => (avoid n x (eq false)).2 (n,j) ⟨h,eq true⟩⟩⟩
  · intro i; cases i; exact cg; exact cf
  · intro i; cases i; exact sg; exact sf
  · intro i; cases i; exact bg; exact bf

end
end Tame.Ray.Box

module

public import PhysicalKey
public import SingleCuts

@[expose] public section

/-!
# Common weights across a sequence of trims

For each trim we collect countably many compact, totally disconnected
sets of rear data. Passing to physical gaps puts every list in one
ambient space. One multiplier there works on the whole sequence and
agrees on different presentations of the same frame. The ambient
level is closed in this compact space, so limits of physical keys
at the same level avoid the prescribed exceptional sets as well.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

variable (K : Knot) {τ w : ℝ}

namespace Rear

private theorem small_image_data {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} {f : X → Data} (hc : IsCompact A) (hd : IsTotallyDisconnected A)
    (cf : Continuous f) (hi : InjOn f A) :
    IsCompact (f '' A) ∧ IsTotallyDisconnected (f '' A) := by
  refine ⟨hc.image cf,?_⟩
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let g : A → Data := fun x => f x.val
  have inj : Function.Injective g := fun x y h => Subtype.ext (hi x.property y.property h)
  have cg : Continuous g := cf.comp continuous_subtype_val
  have im : f '' A = range g := by
    ext z
    exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩
  rw [im,(cg.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact hd

/-- Collect the exceptional keys for a single trim, splitting the frames
into two closed halves so that their keys recover the parameters. -/
private theorem key_obstacles (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (S : Set (Set (FrameBase τ))) (cs : S.Countable)
    (small : ∀ A ∈ S, IsCompact A ∧ IsTotallyDisconnected A ∧
      ∀ x ∈ A, GoodRear K hw hs x)
    (D : Set (Set Data)) (cd : D.Countable)
    (extra : ∀ U ∈ D, IsCompact U ∧ IsTotallyDisconnected U) :
    ∃ E : Set (Set Data), E.Countable ∧
      (∀ V ∈ E, IsCompact V ∧ IsTotallyDisconnected V) ∧
      D ⊆ E ∧ ∀ x : FrameBase τ, key K hw hs x ∉ ⋃₀ E →
        GoodRear K hw hs x ∧ (∀ A ∈ S, x ∉ A) ∧ ∀ U ∈ D, key K hw hs x ∉ U := by
  letI : Countable S := cs.to_subtype
  let F (p : S × Bool) := p.1.val ∩ half τ p.2
  let R (p : S × Bool) := key K hw hs '' F p
  have size (p) : IsCompact (R p) ∧ IsTotallyDisconnected (R p) := by
    obtain ⟨hc,hd,hg⟩ := small _ p.1.property
    apply small_image_data (hc.inter_right (closedHalf τ p.2)) _ (key_cont K hw hs)
    · intro x hx y hy e
      exact recover K hw hs ht p.2 hx.2 hy.2 (hg x hx.1) e
    exact fun _ sub => hd _ (sub.trans inter_subset_left)
  obtain ⟨B,cb,good,cover⟩ := bad_cover K hw hs ht
  refine ⟨B ∪ (D ∪ range R),cb.union (cd.union (countable_range R)),?_,
    fun _ hu => Or.inr (Or.inl hu),?_⟩
  · rintro V (h|h|⟨p,rfl⟩)
    · exact good _ h
    · exact extra _ h
    exact size p
  intro x miss
  refine ⟨?_,?_,fun U hu h => miss (mem_sUnion.mpr ⟨U,Or.inr (Or.inl hu),h⟩)⟩
  · by_contra h
    obtain ⟨V,hV,hx⟩ := mem_sUnion.mp (cover x h)
    exact miss (mem_sUnion.mpr ⟨V,Or.inl hV,hx⟩)
  intro A ha hx
  have ex : ∃ i, x ∈ half τ i := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨i,hi⟩ := ex
  let p : S × Bool := (⟨A,ha⟩,i)
  exact miss (mem_sUnion.mpr ⟨R p,Or.inr (Or.inr (mem_range_self p)),x,⟨hx,hi⟩,rfl⟩)

/-- Physical keys at the given weighted level, including limits across trims. -/
def PhysicalSlice {W : ℕ → ℝ} (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (f : ℕ → FrameBase τ → ℝ) (k : Bool) (t : ℝ) : Set Data :=
  closure {d | ∃ a x, growth K (hw a) (hs a) x k * f a x = t ∧
    physicalKey (W a) (key K (hw a) (hs a) x) = d}

set_option maxHeartbeats 900000 in
/-- A scalar multiplier chosen on the common compact space of physical keys. -/
theorem miss_all (k : Bool) (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    (S : ℕ → Set (Set (FrameBase τ))) (cs : ∀ a, (S a).Countable)
    (small : ∀ a, ∀ A ∈ S a, IsCompact A ∧ IsTotallyDisconnected A ∧
      ∀ x ∈ A, GoodRear K (hw a) (hs a) x)
    (D : ℕ → Set (Set Data)) (cd : ∀ a, (D a).Countable)
    (extra : ∀ a, ∀ U ∈ D a, IsCompact U ∧ IsTotallyDisconnected U) :
    ∃ C : ℕ → FrameBase τ → ℝ, (∀ a, Continuous (C a)) ∧
      (∀ a d u, C a (topEdge d,u) = C a (bottom d,u)) ∧
      (∀ a x, C a x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a n x, growth K (hw a) (hs a) x k * C a x = L n →
        GoodRear K (hw a) (hs a) x ∧ (∀ A ∈ S a, x ∉ A) ∧
        ∀ U ∈ D a, key K (hw a) (hs a) x ∉ U) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → C a x = C b y) ∧
      ∀ n a, ∀ U ∈ D a, Disjoint (PhysicalSlice K hw hs C k (L n))
        (physicalKey (W a) '' U) := by
  choose E ce size incl safe using fun a => key_obstacles K ht (hw a) (hs a)
    (S a) (cs a) (small a) (D a) (cd a) (extra a)
  let T := ⋃ a, (fun V => physicalKey (W a) '' V) '' E a
  have ct : T.Countable := countable_iUnion (fun a => (ce a).image _)
  have thin : ∀ V ∈ T, IsCompact V ∧ IsTotallyDisconnected V := by
    intro V hv
    obtain ⟨a,U,hu,rfl⟩ := mem_iUnion.mp hv
    exact small_image_data (size a U hu).1 (size a U hu).2
      (physicalKey_cont (W a)) (physicalKey_inj (hs a)).injOn
  obtain ⟨B,cb,inside⟩ := physicalKey_compact K τ
  letI : CompactSpace B := isCompact_iff_compactSpace.mp cb
  letI : Countable T := ct.to_subtype
  let π (a : ℕ) (x : FrameBase τ) : B :=
    ⟨physicalKey (W a) (key K (hw a) (hs a) x),inside (W a) (hw a) (hs a) x⟩
  have cp (a) : Continuous (π a) :=
    ((physicalKey_cont (W a)).comp (key_cont K (hw a) (hs a))).subtype_mk _
  let R (v : T) : Set B := Subtype.val ⁻¹' v.val
  have sr (v : T) : IsCompact (R v) ∧ IsTotallyDisconnected (R v) := by
    obtain ⟨compact,disc⟩ := thin _ v.property
    refine ⟨(compact.isClosed.preimage continuous_subtype_val).isCompact,?_⟩
    apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn Subtype.val_injective
    exact fun _ sub => disc _ (sub.trans (image_preimage_subset _ _))
  obtain ⟨f,bound,avoid⟩ := many_weights (fun x : B => readGap k x.val)
    ((readGap_cont k).comp continuous_subtype_val) hL R (fun v => (sr v).1) (fun v => (sr v).2)
  let P (n : ℕ) := {v : B | readGap k v.val * f v = L n}
  have hit_inside (n a x) (hit : growth K (hw a) (hs a) x k * f (π a x) = L n) :
      π a x ∈ P n := by
    change readGap k (physicalKey (W a) (key K (hw a) (hs a) x)) * f (π a x) = L n
    rw [physicalKey_read, readGap_key]
    exact hit
  refine ⟨fun a => f ∘ π a,fun a => f.continuous.comp (cp a),?_,fun a x => bound (π a x),?_,?_,?_⟩
  · intro a d u
    apply congrArg f
    exact Subtype.ext (congrArg (physicalKey (W a)) (key_seam K (hw a) (hs a) d u))
  · intro a n x hit
    apply safe a x
    intro h
    obtain ⟨V,hv,hx⟩ := mem_sUnion.mp h
    have ht' : physicalKey (W a) '' V ∈ T := mem_iUnion.mpr ⟨a,V,hv,rfl⟩
    exact avoid n ⟨_,ht'⟩ (π a x) (mem_image_of_mem (physicalKey (W a)) hx) (hit_inside n a x hit)
  · intro a b x y base gaps
    apply congrArg f
    exact Subtype.ext (physicalKey_eq K (hw a) (hs a) (hw b) (hs b) base gaps)
  intro n a U hu
  have closed : IsClosed (P n) := isClosed_eq
    (((readGap_cont k).comp continuous_subtype_val).mul f.continuous) continuous_const
  have sub : PhysicalSlice K hw hs (fun b => f ∘ π b) k (L n) ⊆ Subtype.val '' P n := by
    apply closure_minimal _ (closed.isCompact.image continuous_subtype_val).isClosed
    rintro _ ⟨b,x,hx,rfl⟩
    exact ⟨π b x,hit_inside n b x hx,rfl⟩
  have ht' : physicalKey (W a) '' U ∈ T := mem_iUnion.mpr ⟨a,U,incl a hu,rfl⟩
  apply Set.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨v,hv,rfl⟩ := sub hd
  exact avoid n ⟨_,ht'⟩ v hd' hv

end Rear

set_option maxHeartbeats 900000 in
/-- Simultaneous avoidance with both coordinate multipliers depending
only on the base and physical gaps, independently of the trim. -/
theorem avoid_all_slices (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    {L : ℕ → Bool → ℝ} (hL : ∀ n i, 0 < L n i)
    (S : ℕ → Set (Set (FrameBase τ))) (cs : ∀ a, (S a).Countable)
    (small : ∀ a, ∀ A ∈ S a, IsCompact A ∧ RearCuttable K (hw a) (hs a) A)
    (D : ℕ → Set (Set Rear.Data)) (cd : ∀ a, (D a).Countable)
    (extra : ∀ a, ∀ U ∈ D a, IsCompact U ∧ IsTotallyDisconnected U) :
    ∃ C : ℕ → Bool → FrameBase τ → ℝ, (∀ a i, Continuous (C a i)) ∧
      (∀ a i d u, C a i (topEdge d,u) = C a i (bottom d,u)) ∧
      (∀ a i x, C a i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a n x, (∀ i, growth K (hw a) (hs a) x i * C a i x = L n i) →
        GoodRear K (hw a) (hs a) x ∧ ∀ A ∈ S a, x ∉ A) ∧
      (∀ a n i x, growth K (hw a) (hs a) x i * C a i x = L n i →
        GoodRear K (hw a) (hs a) x ∧ ∀ U ∈ D a, Rear.key K (hw a) (hs a) x ∉ U) ∧
      (∀ a n i, ∀ A ∈ S a, IsTotallyDisconnected
        (A ∩ {x | growth K (hw a) (hs a) x i * C a i x = L n i})) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y) ∧
      ∀ n i a, ∀ U ∈ D a,
        Disjoint (Rear.PhysicalSlice K hw hs (fun b => C b i) i (L n i))
          (Rear.physicalKey (W a) '' U) := by
  letI : ∀ a, Countable (S a) := fun a => (cs a).to_subtype
  choose F smallF thin using fun a (A : S a) => (small a A.val A.property).2
  let R (a : ℕ) (p : S a × ℕ) := F a p.1 p.2
  have smallR (a) : ∀ V ∈ range (R a), IsCompact V ∧ IsTotallyDisconnected V ∧
      ∀ x ∈ V, GoodRear K (hw a) (hs a) x := by
    rintro _ ⟨p,rfl⟩
    exact smallF a p.1 p.2
  obtain ⟨f,cf,sf,bf,off,fcompat,fdisjoint⟩ := Rear.miss_all K true ht W hw hs
    (L := fun n => L n true) (fun n => hL n true) (fun a => range (R a))
    (fun a => countable_range _) smallR D cd extra
  let E (a : ℕ) (p : S a × ℕ) := p.1.val ∩
    {x | growth K (hw a) (hs a) x true * f a x = L p.2 true}
  have smallE (a p) : IsCompact (E a p) ∧ IsTotallyDisconnected (E a p) ∧
      ∀ x ∈ E a p, GoodRear K (hw a) (hs a) x := by
    refine ⟨(small a _ p.1.property).1.inter_right
      (isClosed_eq ((growth_continuous K (hw a) (hs a) true).mul (cf a)) continuous_const),
      thin a p.1 (E a p) inter_subset_left ?_,fun x h => (off a p.2 x h.2).1⟩
    exact fun m x h => (off a p.2 x h.2).2.1 _ (mem_range_self (p.1,m))
  let T (a : ℕ) := range (R a) ∪ range (E a)
  have smallT (a) : ∀ V ∈ T a, IsCompact V ∧ IsTotallyDisconnected V ∧
      ∀ x ∈ V, GoodRear K (hw a) (hs a) x := by
    rintro V (h|⟨p,rfl⟩)
    · exact smallR a V h
    exact smallE a p
  obtain ⟨g,cg,sg,bg,avoid,gcompat,gdisjoint⟩ := Rear.miss_all K false ht W hw hs
    (L := fun n => L n false) (fun n => hL n false) T
    (fun a => (countable_range _).union (countable_range _)) smallT D cd extra
  refine ⟨fun a i => if i then f a else g a,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a i; cases i; exact cg a; exact cf a
  · intro a i; cases i; exact sg a; exact sf a
  · intro a i; cases i; exact bg a; exact bf a
  · intro a n x eq
    refine ⟨(off a n x (eq true)).1,?_⟩
    intro A ha h
    let p : S a × ℕ := (⟨A,ha⟩,n)
    exact (avoid a n x (eq false)).2.1 (E a p) (Or.inr (mem_range_self p)) ⟨h,eq true⟩
  · intro a n i x eq
    cases i
    · exact ⟨(avoid a n x eq).1,(avoid a n x eq).2.2⟩
    exact ⟨(off a n x eq).1,(off a n x eq).2.2⟩
  · intro a n i A ha
    let j : S a := ⟨A,ha⟩
    cases i
    · apply thin a j _ inter_subset_left
      exact fun m x h => (avoid a n x h.2).2.1 (R a (j,m)) (Or.inl (mem_range_self (j,m)))
    exact (smallE a (j,n)).2.1
  · intro a b x y base gaps i
    cases i
    · exact gcompat a b x y base gaps
    exact fcompat a b x y base gaps
  intro n i
  cases i
  · exact gdisjoint n
  exact fdisjoint n

end
end Tame.Ray.Box

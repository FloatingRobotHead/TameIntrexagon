module

public import ProjectedDisk

/-!
# From disjoint annuli to a finite family of disk frames

For each source annulus take a Schoenflies disk on its inner boundary.
The data for different annuli only require that the annuli themselves
are disjoint. The outer disks with their collars attached can overlap.
We prove they are disjoint or strictly nested, recover the immediate
containing disk for each one, and cut all frames simultaneously.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

/-- Each annulus comes with a filling of its last boundary. The
union minus the first boundary is open and misses the source rim. -/
structure Annuli (L : Type) where
  band : L → T × I → StandardDisk
  emb : ∀ i, IsEmbedding (band i)
  separate : ∀ i j, i ≠ j → Disjoint (range (band i)) (range (band j))
  cap : L → StandardDisk → StandardDisk
  disk : ∀ i, IsEmbedding (cap i)
  seam : ∀ i, range (fun s => band i (s,1)) = range (cap i ∘ diskBoundary)
  clean : ∀ i z, ‖z.val‖ < 1 → cap i z ∉ range (band i)
  open_inside : ∀ i, IsOpen ((range (band i) ∪ range (cap i)) \ range (fun s => band i (s,0)))
  inner : ∀ i s, diskBoundary s ∉ range (band i) ∪ range (cap i)

namespace Annuli
variable {L : Type} (A : Annuli L)

def region (i : L) := range (A.band i) ∪ range (A.cap i)
def rim (i : L) := range (fun s => A.band i (s,0))
def core (i : L) := A.region i \ range (A.band i)
def span : Option L → Set StandardDisk
  | none => univ
  | some i => A.region i

theorem outer_exists (i : L) : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    (∀ s, d (diskBoundary s) = A.band i (s,0)) ∧ range d = A.region i :=
  splice_cap (A.emb i) (A.disk i) (A.seam i) (A.clean i)

def outer (i : L) := (A.outer_exists i).choose

theorem outer_emb (i : L) : IsEmbedding (A.outer i) :=
  (A.outer_exists i).choose_spec.1.isEmbedding

theorem outer_bd (i : L) (s : T) : A.outer i (diskBoundary s) = A.band i (s,0) :=
  (A.outer_exists i).choose_spec.2.1 s

theorem outer_range (i : L) : range (A.outer i) = A.region i :=
  (A.outer_exists i).choose_spec.2.2

theorem band_sub (i : L) : range (A.band i) ⊆ A.region i := subset_union_left
theorem rim_sub (i : L) : A.rim i ⊆ range (A.band i) := by
  rintro _ ⟨s,rfl⟩
  exact mem_range_self _

theorem cap_sub (i : L) : A.core i ⊆ range (A.cap i) := by
  rintro _ ⟨h,e⟩
  exact h.resolve_left e

theorem avoids_edge (i : L) (s) : A.cap i (diskBoundary s) ∈ range (A.band i) := by
  have m : A.cap i (diskBoundary s) ∈ range (A.cap i ∘ diskBoundary) := mem_range_self _
  rw [← A.seam] at m
  obtain ⟨t,ht⟩ := m
  exact ⟨_,ht⟩

theorem before (i : L) (s : T) (r : I) (h : r < 1) :
    A.band i (s,r) ∉ range (A.cap i) := by
  rintro ⟨z,e⟩
  rcases disk_cases z with ⟨t,rfl⟩|hz
  · have m : A.band i (s,r) ∈ range (A.cap i ∘ diskBoundary) := ⟨_,e⟩
    rw [← A.seam] at m
    obtain ⟨u,hu⟩ := m
    exact h.ne (congrArg Prod.snd ((A.emb i).injective hu.symm))
  exact A.clean i z hz ⟨_,e.symm⟩

theorem region_closed (i : L) : IsClosed (A.region i) := by
  rw [← A.outer_range]
  exact (isCompact_range (A.outer_emb i).continuous).isClosed

theorem region_connected (i : L) : IsPreconnected (A.region i) := by
  letI := disk_contractible
  rw [← A.outer_range]
  exact isPreconnected_range (A.outer_emb i).continuous

theorem core_open (i : L) : IsOpen (A.core i) := by
  have e : A.core i = (A.region i \ A.rim i) \ range (A.band i) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,fun m => h.2 (A.rim_sub i m)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [e]
  exact (A.open_inside i).sdiff (isCompact_range (A.emb i).continuous).isClosed

theorem stay_inside {i : L} {S : Set StandardDisk} (conn : IsPreconnected S)
    (d : Disjoint S (range (A.band i))) (m : (S ∩ A.region i).Nonempty) :
    S ⊆ A.core i := by
  obtain ⟨x,xs,xi⟩ := m
  refine conn.subset_left_of_subset_union (A.core_open i) (A.region_closed i).isOpen_compl
    (disjoint_left.mpr fun _ h k => k h.1) ?_ ⟨x,xs,xi,disjoint_left.mp d xs⟩
  intro y hy
  by_cases h : y ∈ A.region i
  · exact .inl ⟨h,disjoint_left.mp d hy⟩
  exact .inr h

/-- Mutual containment of the two boundary annuli would make the
union of the filled disks both open and closed in the source disk. -/
theorem no_cycle {i j : L} (a : range (A.band i) ⊆ A.core j)
    (b : range (A.band j) ⊆ A.core i) : False := by
  letI := disk_contractible
  have e : A.region i ∪ A.region j = A.core i ∪ A.core j := by
    ext x
    constructor
    · rintro (h|h)
      · by_cases k : x ∈ range (A.band i)
        · exact .inr (a k)
        exact .inl ⟨h,k⟩
      by_cases k : x ∈ range (A.band j)
      · exact .inl (b k)
      exact .inr ⟨h,k⟩
    exact fun h => h.imp (·.1) (·.1)
  have c : IsClopen (A.region i ∪ A.region j) :=
    ⟨(A.region_closed i).union (A.region_closed j),
      by rw [e]; exact (A.core_open i).union (A.core_open j)⟩
  rcases isClopen_iff.mp c with h|h
  · have k : A.band i (0,0) ∈ A.region i ∪ A.region j := .inl (A.band_sub i (mem_range_self _))
    rw [h] at k
    exact k
  have k : diskBoundary 0 ∈ A.region i ∪ A.region j := by rw [h]; exact mem_univ _
  exact k.elim (A.inner i 0) (A.inner j 0)

theorem laminar {i j : L} (ne : i ≠ j) (m : (A.region i ∩ A.region j).Nonempty) :
    A.region i ⊆ A.core j ∨ A.region j ⊆ A.core i := by
  by_cases a : Disjoint (A.region i) (range (A.band j))
  · exact .inl (A.stay_inside (A.region_connected i) a m)
  by_cases b : Disjoint (A.region j) (range (A.band i))
  · exact .inr (A.stay_inside (A.region_connected j) b (inter_comm _ _ ▸ m))
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp a
  obtain ⟨y,yj,yi⟩ := not_disjoint_iff.mp b
  exact (A.no_cycle
    (A.stay_inside (isPreconnected_range (A.emb i).continuous) (A.separate i j ne) ⟨y,yi,yj⟩)
    (A.stay_inside (isPreconnected_range (A.emb j).continuous) (A.separate j i ne.symm)
      ⟨x,xj,xi⟩)).elim


theorem core_strict (i : L) : A.core i ⊂ A.region i :=
  ⟨fun _ h => h.1,fun h => (h (A.band_sub i (mem_range_self (0,0)))).2 (mem_range_self _)⟩

theorem below {i j : L} (h : A.region i ⊂ A.region j) : A.region i ⊆ A.core j := by
  have ne : i ≠ j := by rintro rfl; exact h.2 (Subset.refl _)
  have m : A.band i (0,0) ∈ A.region i := A.band_sub i (mem_range_self _)
  rcases A.laminar ne ⟨_,m,h.1 m⟩ with k|k
  · exact k
  exact (h.2 (k.trans (A.core_strict i).1)).elim

theorem proper (i : L) : A.region i ⊂ A.span none :=
  ⟨subset_univ _,fun h => A.inner i 0 (h (mem_univ _))⟩

theorem order {v w : Option L} (ne : v ≠ w) (m : (A.span v ∩ A.span w).Nonempty) :
    A.span v ⊂ A.span w ∨ A.span w ⊂ A.span v := by
  cases v <;> cases w
  · exact (ne rfl).elim
  · exact .inr (A.proper _)
  · exact .inl (A.proper _)
  · rcases A.laminar (fun h => ne (congrArg some h)) m with h|h
    · exact .inl (lt_of_le_of_lt h (A.core_strict _))
    exact .inr (lt_of_le_of_lt h (A.core_strict _))

variable [Fintype L]

theorem exists_parent (i : L) : ∃ v, A.region i ⊂ A.span v ∧
    ∀ w, A.region i ⊂ A.span w → A.span v ⊆ A.span w := by
  let S := {v | A.region i ⊂ A.span v}
  obtain ⟨v,hv,p⟩ := Set.Finite.exists_minimalFor A.span S S.toFinite ⟨none,A.proper i⟩
  change A.region i ⊂ A.span v at hv
  refine ⟨v,hv,?_⟩
  intro w hw
  by_cases e : v = w
  · subst w; exact Subset.refl _
  have m : A.band i (0,0) ∈ A.region i := A.band_sub i (mem_range_self _)
  exact (A.order e ⟨_,hv.1 m,hw.1 m⟩).elim (·.1) (fun h => p hw h.1)

def parent (i : L) := (A.exists_parent i).choose
abbrev Holes (v : Option L) := {i : L // A.parent i = v}

theorem parent_lt (i : L) : A.region i ⊂ A.span (A.parent i) :=
  (A.exists_parent i).choose_spec.1

theorem closest {i : L} {v : Option L} (h : A.region i ⊂ A.span v) :
    A.span (A.parent i) ⊆ A.span v :=
  (A.exists_parent i).choose_spec.2 _ h

theorem child_lt {v : Option L} (i : A.Holes v) :
    A.region i.val ⊂ A.span v := by simpa only [i.property] using A.parent_lt i.val

theorem siblings {v : Option L} (i j : A.Holes v) (ne : i ≠ j) :
    Disjoint (A.region i.val) (A.region j.val) := by
  apply disjoint_left.mpr
  intro x a b
  rcases A.order (v := some i.val) (w := some j.val)
    (fun e => ne (Subtype.ext (Option.some.inj e))) ⟨x,a,b⟩ with h|h
  · have k := A.closest (i := i.val) h
    rw [i.property] at k
    exact (A.child_lt j).2 k
  have k := A.closest (i := j.val) h
  rw [j.property] at k
  exact (A.child_lt i).2 k

/-- Each strict descendant lies inside a direct child. -/
theorem through_child {i : L} {v : Option L} (h : A.region i ⊂ A.span v) :
    ∃ j : A.Holes v, A.region i ⊆ A.region j.val := by
  let S := {j | A.region i ⊆ A.region j ∧ A.region j ⊂ A.span v}
  obtain ⟨j,⟨a,b⟩,p⟩ := Set.Finite.exists_maximalFor A.region S S.toFinite
    ⟨i,Subset.refl _,h⟩
  have e : A.parent j = v := by
    by_contra ne
    have k := A.closest b
    have d := A.parent_lt j
    have m : A.band j (0,0) ∈ A.region j := A.band_sub j (mem_range_self _)
    rcases A.order ne ⟨_,d.1 m,b.1 m⟩ with l|l
    · cases u : A.parent j with
      | none => rw [u] at l; exact l.2 (subset_univ _)
      | some t =>
        rw [u] at l d
        exact d.2 (p (j := t) ⟨a.trans d.1,l⟩ d.1)
    exact l.2 k
  exact ⟨⟨j,e⟩,a⟩


def piece : Option L → StandardDisk → StandardDisk
  | none => id
  | some i => A.cap i

omit [Fintype L] in
theorem piece_emb (v : Option L) : IsEmbedding (A.piece v) := by
  cases v
  · exact IsEmbedding.id
  exact A.disk _

omit [Fintype L] in
theorem piece_sub (v : Option L) : range (A.piece v) ⊆ A.span v := by
  cases v
  · exact subset_univ _
  exact subset_union_right

omit [Fintype L] in
theorem sits {i : L} {v : Option L} (h : A.region i ⊂ A.span v) :
    A.region i ⊆ range (A.piece v) := by
  cases v
  · exact fun x _ => ⟨x,rfl⟩
  exact (A.below h).trans (A.cap_sub _)

omit [Fintype L] in
theorem avoids_boundary {i : L} {v : Option L} (h : A.region i ⊂ A.span v) (s : T) :
    A.piece v (diskBoundary s) ∉ A.region i := by
  cases v with
  | none => exact A.inner i s
  | some j => exact fun m => (A.below h m).2 (A.avoids_edge j s)

def hole {v : Option L} (i : A.Holes v) := invFun (A.piece v) ∘ A.outer i.val

theorem coord {v : Option L} (i : A.Holes v) : A.piece v ∘ A.hole i = A.outer i.val := by
  funext z
  have r : A.outer i.val z ∈ A.region i.val := by rw [← A.outer_range]; exact mem_range_self _
  obtain ⟨w,e⟩ := A.sits (A.child_lt i) r
  change A.piece v (invFun (A.piece v) (A.outer i.val z)) = _
  rw [← e,leftInverse_invFun (A.piece_emb v).injective]

theorem coord_mem {v : Option L} (i : A.Holes v) (z : StandardDisk) :
    A.piece v (A.hole i z) ∈ A.region i.val := by
  rw [← A.outer_range,show A.piece v (A.hole i z) = _ from congrFun (A.coord i) z]
  exact mem_range_self _

def body (v : Option L) :=
  {z | ∀ i : A.Holes v, A.piece v z ∉ A.region i.val \ A.rim i.val}

theorem body_closed (v : Option L) : IsClosed (A.body v) := by
  have e : A.body v = ⋂ i : A.Holes v,
      A.piece v ⁻¹' (A.region i.val \ A.rim i.val)ᶜ := by
    ext z
    rw [mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun i =>
    (A.open_inside i.val).isClosed_compl.preimage (A.piece_emb v).continuous

theorem body_edge {v : Option L} (i : A.Holes v) (z : StandardDisk) :
    A.hole i z ∈ A.body v ↔ ∃ s, diskBoundary s = z := by
  constructor
  · intro h
    have m : A.piece v (A.hole i z) ∈ A.rim i.val := by
      by_contra e
      exact h i ⟨A.coord_mem i z,e⟩
    obtain ⟨s,e⟩ := m
    exact ⟨s,(A.outer_emb i.val).injective
      ((A.outer_bd _ _).trans (e.trans (congrFun (A.coord i) z)))⟩
  rintro ⟨s,rfl⟩ j ⟨h,k⟩
  by_cases e : i = j
  · subst j
    exact k ⟨s,((congrFun (A.coord i) _).trans (A.outer_bd _ _)).symm⟩
  exact disjoint_left.mp (A.siblings i j e) (A.coord_mem i _) h

def frame (v : Option L) : DiskFrame (A.Holes v) where
  body := A.body v
  closed := A.body_closed v
  hole := A.hole
  emb i := by
    apply (A.piece_emb v).of_comp_iff.mp
    rw [A.coord]
    exact A.outer_emb i.val
  sep i j e := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,h⟩
    exact disjoint_left.mp (A.siblings i j e) (A.coord_mem i z) (h ▸ A.coord_mem j w)
  cover z := by
    by_cases h : z ∈ A.body v
    · exact .inl h
    change ¬ ∀ i : A.Holes v, A.piece v z ∉ A.region i.val \ A.rim i.val at h
    push Not at h
    obtain ⟨i,m,_⟩ := h
    rw [← A.outer_range] at m
    obtain ⟨w,e⟩ := m
    exact .inr ⟨i,w,(A.piece_emb v).injective ((congrFun (A.coord i) w).trans e)⟩
  edge := A.body_edge
  outside s := fun i m => A.avoids_boundary (A.child_lt i) s m.1


theorem only_rim {v : Option L} {i : L} {x : StandardDisk} (h : A.region i ⊂ A.span v)
    (m : x ∈ A.piece v '' A.body v) (p : x ∈ A.region i) : x ∈ A.rim i := by
  obtain ⟨j,sub⟩ := A.through_child h
  obtain ⟨z,hz,rfl⟩ := m
  have r : A.piece v z ∈ A.rim j.val := by
    by_contra e
    exact hz j ⟨sub p,e⟩
  by_cases eq : i = j.val
  · rw [eq]; exact r
  rcases A.laminar eq ⟨_,p,sub p⟩ with g|g
  · exact ((g p).2 (A.rim_sub _ r)).elim
  exact ((A.core_strict i).2 (sub.trans g)).elim

theorem no_overlap {v w : Option L} {x : StandardDisk} (h : A.span v ⊂ A.span w)
    (m : x ∈ A.piece v '' A.body v) (p : x ∈ A.piece w '' A.body w) : False := by
  cases v with
  | none => exact h.2 (subset_univ _)
  | some i =>
    obtain ⟨z,_,rfl⟩ := m
    obtain ⟨s,e⟩ := A.only_rim (i := i) h p (.inr (mem_range_self _))
    exact A.before i s 0 zero_lt_one ⟨z,e.symm⟩

theorem piece_apart (v w : Option L) (ne : v ≠ w) :
    Disjoint (A.piece v '' A.body v) (A.piece w '' A.body w) := by
  apply disjoint_left.mpr
  intro x m p
  rcases A.order ne ⟨x,A.piece_sub v (image_subset_range _ _ m),
    A.piece_sub w (image_subset_range _ _ p)⟩ with h|h
  · exact A.no_overlap h m p
  exact A.no_overlap h p m

theorem cut (i : L) (s : T) (t : I) (l : 0 < t) (r : t < 1) (v : Option L) :
    A.band i (s,t) ∉ A.piece v '' A.body v := by
  intro h
  have hv := A.piece_sub v (image_subset_range _ _ h)
  have hi : A.band i (s,t) ∈ A.region i := A.band_sub _ (mem_range_self _)
  by_cases e : v = some i
  · subst v
    exact A.before i s t r (image_subset_range _ _ h)
  rcases A.order e ⟨_,hv,hi⟩ with k|k
  · cases v with
    | none => exact k.2 (subset_univ _)
    | some j => exact (A.below (i := j) k hv).2 (mem_range_self _)
  obtain ⟨a,eq⟩ := A.only_rim k h hi
  exact l.ne (congrArg Prod.snd ((A.emb i).injective eq))

/-- Canonical reindexing by the immediate containing piece. -/
def labels : (Σ v, A.Holes v) ≃ L := Equiv.sigmaFiberEquiv A.parent

def source : SourceCut where
  V := Option L
  root := none
  holes := A.Holes
  frame := A.frame
  piece := A.piece
  piece_emb := A.piece_emb
  piece_apart := A.piece_apart
  outer _ := rfl
  child a := some (A.labels a)
  uniq := Option.some_injective _ |>.comp A.labels.injective
  top _ := by simp
  collar a := A.band (A.labels a)
  separate a b h := A.separate _ _ (A.labels.injective.ne h)
  cut a := A.cut (A.labels a)
  inlet a := by
    congr 1
    funext s
    exact ((congrFun (A.coord a.2) _).trans (A.outer_bd _ s)).symm
  outlet a := A.seam (A.labels a)


end Annuli

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Data for the original projected map. Each band is considered
separately. There is no input about which bands are paired, where
one cap lies relative to another, or how the disk splits into pieces. -/
structure BandProjection (f : StandardDisk → X) (U : Set X) where
  L : Type
  [finite : Fintype L]
  A : Annuli L
  locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ a s, A.band a (s,halfLevel) = z
  chart : L → T × I × I → X
  emb : ∀ a, IsEmbedding (chart a)
  axis : ∀ a s t, chart a (s,t,halfLevel) = f (A.band a (s,t))
  apart : ∀ a b, Disjoint (range (fun s => chart a (s,halfLevel,halfLevel)))
      (range (fun s => chart b (s,halfLevel,halfLevel))) →
    Disjoint (range (chart a)) (range (chart b))
  compatible : ∀ a b, a ≠ b → ∀ s t,
    chart a (s,halfLevel,halfLevel) = chart b (t,halfLevel,halfLevel) →
      ∀ u v, chart a (s,u,v) = chart b (t,v,u)
  axes : ∀ a s u v, 0 < u → u < 1 → 0 < v → v < 1 →
    chart a (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel
  safe : ∀ a, range (chart a) ⊆ U

attribute [instance] BandProjection.finite

namespace BandProjection
variable {f : StandardDisk → X} {C : T → X} {U : Set X} (G : BandProjection f U)

def projected : ProjectedDisk f U where
  toSourceCut := G.A.source
  locus z := by
    rw [G.locus]
    constructor
    · rintro ⟨a,s,h⟩
      obtain ⟨b,rfl⟩ := G.A.labels.surjective a
      exact ⟨b,s,h⟩
    rintro ⟨b,s,h⟩
    exact ⟨G.A.labels b,s,h⟩
  chart a := G.chart (G.A.labels a)
  emb a := G.emb _
  axis a := G.axis _
  apart a b := G.apart _ _
  compatible a b h := G.compatible _ _ (G.A.labels.injective.ne h)
  axes a := G.axes _
  safe a := G.safe _

include G in
theorem resolve (cf : Continuous f) (two : AtMostTwo f)
    (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U :=
  G.projected.resolve cf two bd prop

end BandProjection
end
end WeakSakuma
end

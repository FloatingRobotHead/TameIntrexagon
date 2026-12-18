module

public import PairResolution

/-!
# Recovering the matching from the projected double locus

An embedded disk in a two-sheeted cover projects with multiplicity at most
two. Given isolated transverse product charts, source cuts and the locus of
noninjectivity, recover the permutation of collars by connectedness, prove
that this permutation is a fixed-point-free involution, prove the retained
pieces are embedded and disjoint, and perform simultaneous resolution.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

def AtMostTwo {D X : Type*} (f : D → X) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → f x = f y → f x = f z → y = z

theorem AtMostTwo.proj {X : Type} [TopologicalSpace X] {p : Tower.ConnectedCover X}
    (two : p.Two) {D : Type*} {d : D → p.E} (hd : Injective d) :
    AtMostTwo (p.q ∘ d) := by
  intro x y z a b e h
  obtain ⟨u,v,_,_,_,k⟩ := two (p.q (d x))
  rcases k (d x) rfl with i|i <;> rcases k (d y) e.symm with j|j <;>
    rcases k (d z) h.symm with l|l <;>
    first | exact (a (hd (i.trans j.symm))).elim
          | exact (b (hd (i.trans l.symm))).elim
          | exact hd (j.trans l.symm)

/-- Only geometry in the source is recorded here. The two sides of each
annulus have a trace on their respective retained pieces. -/
structure SourceCut where
  V : Type
  [finite : Fintype V]
  root : V
  holes : V → Type
  [small : ∀ v, Finite (holes v)]
  frame : ∀ v, DiskFrame (holes v)
  piece : V → StandardDisk → StandardDisk
  piece_emb : ∀ v, IsEmbedding (piece v)
  piece_apart : ∀ v w, v ≠ w →
    Disjoint (piece v '' (frame v).body) (piece w '' (frame w).body)
  outer : ∀ s, piece root (diskBoundary s) = diskBoundary s
  child : (Σ v, holes v) → V
  uniq : Injective child
  top : ∀ a, child a ≠ root
  collar : (Σ v, holes v) → T × I → StandardDisk
  separate : ∀ a b, a ≠ b → Disjoint (range (collar a)) (range (collar b))
  cut : ∀ a s r, 0 < r → r < 1 →
    ∀ j, collar a (s,r) ∉ piece j '' (frame j).body
  inlet : ∀ a, range (fun s => collar a (s,0)) =
    range (fun s => piece a.1 ((frame a.1).hole a.2 (diskBoundary s)))
  outlet : ∀ a, range (fun s => collar a (s,1)) = range (piece (child a) ∘ diskBoundary)

attribute [instance] SourceCut.finite SourceCut.small

abbrev SourceCut.Label (K : SourceCut) := Σ v, K.holes v

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Pre-surgery geometry. Away from collars the map has no double points.
Every collar maps to a horizontal sheet in a chart. At a common central
point two charts may be written as transposes of one another. No mate
permutation or data about the new disk are part of the input. -/
structure ProjectedDisk (f : StandardDisk → X) (U : Set X) extends SourceCut where
  locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ a s, collar a (s,halfLevel) = z
  chart : (Σ v, holes v) → T × I × I → X
  emb : ∀ a, IsEmbedding (chart a)
  axis : ∀ a s t, chart a (s,t,halfLevel) = f (collar a (s,t))
  apart : ∀ a b, Disjoint (range (fun s => chart a (s,halfLevel,halfLevel)))
      (range (fun s => chart b (s,halfLevel,halfLevel))) →
    Disjoint (range (chart a)) (range (chart b))
  compatible : ∀ a b, a ≠ b → ∀ s t,
    chart a (s,halfLevel,halfLevel) = chart b (t,halfLevel,halfLevel) →
      ∀ u v, chart a (s,u,v) = chart b (t,v,u)
  axes : ∀ a s u v, 0 < u → u < 1 → 0 < v → v < 1 →
    chart a (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel
  safe : ∀ a, range (chart a) ⊆ U

namespace ProjectedDisk
variable {f : StandardDisk → X} {C : T → X} {U : Set X} (G : ProjectedDisk f U)

def center (a : G.Label) (s : T) := G.chart a (s,halfLevel,halfLevel)

omit [T2Space X] in
theorem center_cont (a : G.Label) : Continuous (G.center a) :=
  (G.emb a).continuous.comp (continuous_id.prodMk continuous_const)

omit [T2Space X] in
theorem center_eq (a : G.Label) (s : T) :
    G.center a s = f (G.collar a (s,halfLevel)) :=
  G.axis _ _ _

omit [T2Space X] in
theorem another (a : G.Label) (s : T) : ∃ b, a ≠ b ∧ G.center a s ∈ range (G.center b) := by
  obtain ⟨w,ne,eq⟩ := (G.locus _).mpr ⟨a,s,rfl⟩
  obtain ⟨b,t,rfl⟩ := (G.locus w).mp ⟨_,ne.symm,eq.symm⟩
  have e : G.center a s = G.center b t := by rwa [G.center_eq,G.center_eq]
  refine ⟨b,?_,t,e.symm⟩
  rintro rfl
  have : s = t := congrArg Prod.fst ((G.emb _).injective e)
  exact ne (by rw [this])

omit [T2Space X] in
theorem only (two : AtMostTwo f) {a b c : G.Label} (ab : a ≠ b) (ac : a ≠ c)
    {x : X} (ha : x ∈ range (G.center a)) (hb : x ∈ range (G.center b))
    (hc : x ∈ range (G.center c)) : b = c := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,ht⟩ := hb
  obtain ⟨u,hu⟩ := hc
  rw [G.center_eq,G.center_eq] at ht hu
  have e := two _ _ _ (fun e => disjoint_left.mp (G.separate _ _ ab) (mem_range_self _) ⟨_,e.symm⟩)
    (fun e => disjoint_left.mp (G.separate _ _ ac) (mem_range_self _) ⟨_,e.symm⟩) ht.symm hu.symm
  by_contra ne
  exact disjoint_left.mp (G.separate _ _ ne) (mem_range_self _) ⟨_,e.symm⟩

/-- The second lift cannot jump among the finitely many circles. -/
theorem other_circle (two : AtMostTwo f) (a : G.Label) :
    ∃ b, a ≠ b ∧ range (G.center a) ⊆ range (G.center b) := by
  obtain ⟨b,ab,start⟩ := G.another a 0
  let R := { c : G.Label // a ≠ c ∧ b ≠ c }
  let S := ⋃ c : R, range (G.center c.val)
  have cl (c) := (isCompact_range (G.center_cont c)).isClosed
  have cs : IsClosed S := isClosed_iUnion_of_finite (fun c => cl c.val)
  have sub : range (G.center a) ⊆ range (G.center b) ∪ S := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨c,ac,h⟩ := G.another a s
    by_cases bc : b = c
    · exact .inl (bc.symm ▸ h)
    exact .inr (mem_iUnion.mpr ⟨⟨c,ac,bc⟩,h⟩)
  refine ⟨b,ab,?_⟩
  intro x hx
  rcases sub hx with h|h
  · exact h
  obtain ⟨z,za,zb,zs⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_range (G.center_cont a)) _ _ (cl b) cs sub
    ⟨_,mem_range_self 0,start⟩ ⟨x,hx,h⟩
  obtain ⟨c,zc⟩ := mem_iUnion.mp zs
  exact (c.property.2 (G.only two ab c.property.1 za zb zc)).elim

def mate (two : AtMostTwo f) (a : G.Label) := (G.other_circle two a).choose

theorem no_fixed (two : AtMostTwo f) (a : G.Label) : a ≠ G.mate two a :=
  (G.other_circle two a).choose_spec.1

theorem paired (two : AtMostTwo f) (a : G.Label) :
    range (G.center a) ⊆ range (G.center (G.mate two a)) :=
  (G.other_circle two a).choose_spec.2

theorem invol (two : AtMostTwo f) : Involutive (G.mate two) := by
  intro a
  have mem : G.center a 0 ∈ range (G.center a) := mem_range_self _
  exact G.only two (G.no_fixed _ _) (G.no_fixed two a).symm (G.paired two a mem)
    (G.paired two _ (G.paired two a mem)) mem

theorem matching (two : AtMostTwo f) (a : G.Label) (s : T) :
    ∃ t, ∀ u v, G.chart a (s,u,v) = G.chart (G.mate two a) (t,v,u) := by
  obtain ⟨t,e⟩ := G.paired two a (mem_range_self s)
  exact ⟨t,G.compatible _ _ (G.no_fixed two a) s t e.symm⟩


omit [T2Space X] in
theorem one_to_one {i : G.V} {z w : StandardDisk} (hz : z ∈ (G.frame i).body)
    (e : f (G.piece i z) = f w) : G.piece i z = w := by
  by_contra ne
  obtain ⟨a,s,h⟩ := (G.locus _).mp ⟨w,ne,e⟩
  have l : 0 < halfLevel := by change (0:ℝ) < 1/2; norm_num
  have r : halfLevel < 1 := by change (1:ℝ)/2 < 1; norm_num
  exact G.cut a s _ l r i ⟨z,hz,h.symm⟩

omit [T2Space X] in
theorem horizontal {a : G.Label} {s : T} {u : I} (hu : 0 < u) (hu' : u < 1) (j : G.V) :
    G.chart a (s,u,halfLevel) ∉ (f ∘ G.piece j) '' (G.frame j).body := by
  rintro ⟨z,hz,e⟩
  rw [G.axis] at e
  exact G.cut _ _ _ hu hu' _ ⟨z,hz,G.one_to_one hz e⟩

theorem clean (two : AtMostTwo f) (a : G.Label) (s : T) (u v : I)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) (j : G.V) :
    G.chart a (s,u,v) ∉ (f ∘ G.piece j) '' (G.frame j).body := by
  intro h
  have in_f : G.chart a (s,u,v) ∈ range f := by
    obtain ⟨z,_,e⟩ := h
    exact ⟨_,e⟩
  rcases G.axes _ _ _ _ hu hu' hv hv' in_f with rfl|rfl
  · obtain ⟨t,eq⟩ := G.matching two a s
    rw [eq] at h
    exact G.horizontal hv hv' _ h
  exact G.horizontal hu hu' _ h

def pairedData (cf : Continuous f) (two : AtMostTwo f)
    (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U) : PairedData C U where
  V := G.V
  root := G.root
  holes := G.holes
  frame := G.frame
  f v := f ∘ G.piece v
  cf v := cf.comp (G.piece_emb v).continuous
  inj v := by
    intro z hz w _ e
    exact (G.piece_emb v).injective (G.one_to_one hz e)
  pairwise v w ne := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨t,ht,e⟩
    exact disjoint_left.mp (G.piece_apart v w ne) ⟨z,hz,rfl⟩ ⟨t,ht,G.one_to_one ht e⟩
  child := G.child
  uniq := G.uniq
  top := G.top
  mate := G.mate two
  invol := G.invol two
  chart := G.chart
  emb := G.emb
  apart a b ne nm := by
    apply G.apart
    apply disjoint_left.mpr
    intro x hx hy
    exact nm (G.only two ne (G.no_fixed two a) hx hy (G.paired two a hx))
  swap a s := by
    simpa only [G.invol two a] using G.matching two (G.mate two a) s
  entry a := by
    simpa only [G.axis,← range_comp,comp_def] using congrArg (f '' ·) (G.inlet a)
  exit a := by
    simpa only [G.axis,← range_comp,comp_def] using congrArg (f '' ·) (G.outlet a)
  clean := G.clean two
  boundary s := by rw [comp_apply,G.outer,bd]
  allowed v x hx := by
    obtain ⟨z,_,rfl⟩ := hx
    rcases disk_cases (G.piece v z) with ⟨s,e⟩|h
    · exact .inl ⟨s,(bd s).symm.trans (congrArg f e)⟩
    exact .inr (prop _ h)
  safe := G.safe

include G in
theorem resolve (cf : Continuous f) (two : AtMostTwo f)
    (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U :=
  (G.pairedData cf two bd prop).resolve

end ProjectedDisk
end
end WeakSakuma
end

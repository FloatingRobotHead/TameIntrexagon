module

public import MultiSurgery

/-!
# Simultaneous resolution from product charts at the old double curves

Each hole corresponds to one side of a cut along a collar. The chart
on this label writes the old transverse sheet horizontally. Its mate
describes the same product with the two transverse coordinates
interchanged, up to reparametrizing the common circle. The old outer
and inner traces are the left and right midpoints of the square. Both
new strips are constructed here, as are the new cap assignments.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Crossing
noncomputable section

def halfLevel : I := ⟨1/2,by constructor <;> norm_num⟩

theorem north_in (s : T) : north (s,0) = (s,0,halfLevel) := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
    norm_num [north,lo,hi,halfLevel]

theorem north_out (s : T) : north (s,1) = (s,halfLevel,1) := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
    norm_num [north,lo,hi,halfLevel]

theorem north_inside (t : I) (z : t ≠ 0) (o : t ≠ 1) :
    0 < lo t ∧ lo t < 1 ∧ 0 < hi t ∧ hi t < 1 := by
  have p := t.property.1.lt_of_ne (fun e => z (Subtype.ext e.symm))
  have q := t.property.2.lt_of_ne (fun e => o (Subtype.ext e))
  change 0 < t.val/2 ∧ t.val/2 < 1 ∧ 0 < (1+t.val)/2 ∧ (1+t.val)/2 < 1
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Data before surgery. Every chart is a closed product neighborhood.
The outgoing labels of a piece index the holes of its retained frame.
The function child refers to the original inside of each circle.
The two traces in each chart specify their images as sets only. -/
structure PairedData (C : T → X) (U : Set X) where
  V : Type
  [finite : Fintype V]
  root : V
  holes : V → Type
  [small : ∀ v, Finite (holes v)]
  frame : ∀ v, DiskFrame (holes v)
  f : V → StandardDisk → X
  cf : ∀ v, Continuous (f v)
  inj : ∀ v, InjOn (f v) (frame v).body
  pairwise : ∀ v w, v ≠ w → Disjoint (f v '' (frame v).body) (f w '' (frame w).body)
  child : (Σ v, holes v) → V
  uniq : Injective child
  top : ∀ a, child a ≠ root
  mate : (Σ v, holes v) → (Σ v, holes v)
  invol : Involutive mate
  chart : (Σ v, holes v) → T × I × I → X
  emb : ∀ a, IsEmbedding (chart a)
  apart : ∀ a b, a ≠ b → b ≠ mate a → Disjoint (range (chart a)) (range (chart b))
  swap : ∀ a s, ∃ t, ∀ u v, chart (mate a) (s,u,v) = chart a (t,v,u)
  entry : ∀ a, range (fun s => chart a (s,0,halfLevel)) =
    range (fun s => f a.1 ((frame a.1).hole a.2 (diskBoundary s)))
  exit : ∀ a, range (fun s => chart a (s,1,halfLevel)) =
    range (f (child a) ∘ diskBoundary)
  clean : ∀ a s u v, 0 < u → u < 1 → 0 < v → v < 1 →
    ∀ j, chart a (s,u,v) ∉ f j '' (frame j).body
  boundary : ∀ s, f root (diskBoundary s) = C s
  allowed : ∀ v x, x ∈ f v '' (frame v).body → x ∈ range C ∪ U
  safe : ∀ a, range (chart a) ⊆ U

attribute [instance] PairedData.finite PairedData.small

namespace PairedData
variable {C : T → X} {U : Set X} (G : PairedData C U)

abbrev Label := Σ v, G.holes v

def rimAt (a : G.Label) (s : T) :=
  G.f a.1 ((G.frame a.1).hole a.2 (diskBoundary s))

omit [T2Space X] in
theorem rim_mem (a : G.Label) (s : T) :
    G.rimAt a s ∈ G.f a.1 '' (G.frame a.1).body :=
  ⟨_,((G.frame a.1).edge _ _).mpr ⟨s,rfl⟩,rfl⟩

theorem rim_embedding (a : G.Label) : IsEmbedding (G.rimAt a) := by
  let u := (G.frame a.1).hole a.2 ∘ diskBoundary
  have iu : IsEmbedding u := ((G.frame a.1).emb a.2).comp boundary_emb
  have inside (s) : u s ∈ (G.frame a.1).body :=
    ((G.frame a.1).edge _ _).mpr ⟨s,rfl⟩
  exact ((G.cf a.1 |>.comp iu.continuous).isClosedEmbedding
    (fun s t e => iu.injective (G.inj _ (inside s) (inside t) e))).isEmbedding

theorem align (a : G.Label) :
    ∃ h : T ≃ₜ T, ∀ s, G.chart a (h s,0,halfLevel) = G.rimAt a s := by
  let p (s : T) := (s,(0 : I),halfLevel)
  have cp : Continuous p := continuous_id.prodMk continuous_const
  have ip : IsEmbedding p :=
    (cp.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)).isEmbedding
  exact trace_matching (G.rim_embedding a) ((G.emb a).comp ip) (G.entry a).symm

def twistAt (a : G.Label) : T ≃ₜ T := (G.align a).choose

def replacement (a : G.Label) : T × I → X :=
  G.chart a ∘ north ∘ (G.twistAt a).prodCongr (Homeomorph.refl I)

theorem replacement_start (a : G.Label) (s : T) :
    G.replacement a (s,0) = G.rimAt a s := by
  change G.chart a (north (G.twistAt a s,0)) = _
  rw [north_in]
  exact (G.align a).choose_spec s

theorem replacement_emb (a : G.Label) : IsEmbedding (G.replacement a) :=
  (G.emb a).comp (strips.1.comp
    ((G.twistAt a).prodCongr (Homeomorph.refl I)).isEmbedding)

omit [T2Space X] in
theorem swap_back (a : G.Label) (s : T) :
    ∃ t, ∀ u v, G.chart a (s,u,v) = G.chart (G.mate a) (t,v,u) := by
  simpa only [G.invol a] using G.swap (G.mate a) s

/-- The other end of the new strip goes to the old inside of its mate. -/
theorem replacement_finish (a : G.Label) :
    range (fun s => G.replacement a (s,1)) =
      range (G.f (G.child (G.mate a)) ∘ diskBoundary) := by
  rw [← G.exit]
  ext x
  have out (s) : G.replacement a (s,1) = G.chart a (G.twistAt a s,halfLevel,1) :=
    congrArg (G.chart a) (north_out _)
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := G.swap_back a (G.twistAt a s)
    exact ⟨t,((out s).trans (ht _ _)).symm⟩
  rintro ⟨s,rfl⟩
  obtain ⟨t,ht⟩ := G.swap a s
  obtain ⟨w,rfl⟩ := (G.twistAt a).surjective t
  exact ⟨w,(out w).trans (ht _ _).symm⟩

theorem replacement_sub (a : G.Label) :
    range (G.replacement a) ⊆ range (G.chart a) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨_,rfl⟩

theorem replacement_apart (a b : G.Label) (ne : a ≠ b) :
    Disjoint (range (G.replacement a)) (range (G.replacement b)) := by
  by_cases m : b = G.mate a
  · subst b
    apply disjoint_left.mpr
    rintro _ ⟨⟨s,u⟩,rfl⟩ ⟨⟨t,v⟩,eq⟩
    obtain ⟨w,hw⟩ := G.swap a (G.twistAt (G.mate a) t)
    have ce : G.chart a (east (w,v)) = G.chart a (north (G.twistAt a s,u)) :=
      (hw (lo v) (hi v)).symm.trans eq
    exact disjoint_left.mp strips.2.2 (mem_range_self _) ⟨(w,v),(G.emb a).injective ce⟩
  exact (G.apart a b ne m).mono (G.replacement_sub _) (G.replacement_sub _)

theorem replacement_contact (a : G.Label) (j : G.V) (x : X)
    (h : x ∈ range (G.replacement a)) (m : x ∈ G.f j '' (G.frame j).body) :
    (j = a.1 ∧ ∃ s, G.replacement a (s,0) = x) ∨
    (j = G.child (G.mate a) ∧
      ∃ s, G.f (G.child (G.mate a)) (diskBoundary s) = x) := by
  have same (i : G.V) (mem : x ∈ G.f i '' (G.frame i).body) : j = i := by
    by_contra ne
    exact disjoint_left.mp (G.pairwise _ _ ne) m mem
  obtain ⟨⟨s,t⟩,rfl⟩ := h
  by_cases z : t = 0
  · subst t
    exact .inl ⟨same _ (by rw [G.replacement_start]; exact G.rim_mem a s),s,rfl⟩
  by_cases o : t = 1
  · subst t
    have e : G.replacement a (s,1) ∈ range (G.f (G.child (G.mate a)) ∘ diskBoundary) := by
      rw [← G.replacement_finish]
      exact ⟨s,rfl⟩
    obtain ⟨u,hu⟩ := e
    exact .inr ⟨same _ ⟨_,(G.frame _).outside u,hu⟩,u,hu⟩
  obtain ⟨l,r,b,d⟩ := north_inside t z o
  exact (G.clean a (G.twistAt a s) _ _ l r b d j m).elim

def surgery : SurgeryData C U where
  V := G.V
  root := G.root
  holes := G.holes
  frame := G.frame
  f := G.f
  cf := G.cf
  inj := G.inj
  pairwise := G.pairwise
  target := G.child ∘ G.mate
  uniq := G.uniq.comp G.invol.injective
  top a := G.top (G.mate a)
  strip := G.replacement
  emb := G.replacement_emb
  apart := G.replacement_apart
  start := G.replacement_start
  finish := G.replacement_finish
  contact := G.replacement_contact
  boundary := G.boundary
  allowed := G.allowed
  safe a := (G.replacement_sub a).trans (G.safe a)

include G in
theorem resolve : ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
    (∀ s, d (diskBoundary s) = C s) ∧
    ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U :=
  G.surgery.resolve

end PairedData
end
end WeakSakuma
end

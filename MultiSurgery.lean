module

public import WeakSakuma

/-!
# Simultaneous resolution of finitely many paired double circles

Cut every source collar at once. Each retained piece is a disk with
finitely many holes. Each outgoing strip fills one hole at one end and
meets the outside edge of one other piece at the other end. Reassigning
these outside edges by an arbitrary permutation preserves uniqueness of
the incoming edge. It follows that the part accessible from the outside
of the original disk is a tree. Cyclic components may be discarded.
The gluing below constructs an actual map from the standard disk, including
its boundary parametrization. The input describes only individual
pieces, strips, and incidences.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

structure DiskFrame (H : Type) where
  body : Set StandardDisk
  closed : IsClosed body
  hole : H → StandardDisk → StandardDisk
  emb : ∀ i, IsEmbedding (hole i)
  sep : ∀ i j, i ≠ j → Disjoint (range (hole i)) (range (hole j))
  cover : ∀ z, z ∈ body ∨ ∃ i, z ∈ range (hole i)
  edge : ∀ i z, hole i z ∈ body ↔ ∃ s, diskBoundary s = z
  outside : ∀ s, diskBoundary s ∈ body

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem no_edge {z : StandardDisk} (h : ‖z.val‖ < 1) (s : T) : diskBoundary s ≠ z := by
  intro eq
  rw [← eq,diskBoundary,diskPoint_norm] at h
  simp at h

namespace DiskFrame
variable {H : Type} [Finite H] (F : DiskFrame H)

/-- Attach independent disks to every hole. No orientation choice for
the inner boundaries is needed here. -/
theorem fill {f : StandardDisk → X} (cf : Continuous f) (inj : InjOn f F.body)
    (g : H → StandardDisk → X) (emb : ∀ i, IsEmbedding (g i))
    (seam : ∀ i s, g i (diskBoundary s) = f (F.hole i (diskBoundary s)))
    (clean : ∀ i z, ‖z.val‖ < 1 → g i z ∉ f '' F.body)
    (dis : ∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j))) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ EqOn d f F.body ∧
      (∀ i z, d (F.hole i z) = g i z) ∧
      range d = f '' F.body ∪ ⋃ i, range (g i) := by
  let L (x : H × StandardDisk) := F.hole x.1 x.2
  have il : Injective L := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    by_cases eq : i = j
    · subst j
      exact Prod.ext rfl ((F.emb i).injective e)
    exact (Set.disjoint_left.mp (F.sep i j eq) (mem_range_self x) ⟨y,e.symm⟩).elim
  let d := extend L (fun x => g x.1 x.2) f
  have inside (i : H) (z : StandardDisk) : d (F.hole i z) = g i z :=
    il.extend_apply _ _ (i,z)
  have keep : EqOn d f F.body := by
    intro z hz
    by_cases h : z ∈ range L
    · obtain ⟨⟨i,t⟩,rfl⟩ := h
      obtain ⟨s,rfl⟩ := (F.edge i t).mp hz
      exact (inside i _).trans (seam i s)
    exact extend_apply' _ _ _ h
  have cd : Continuous d := by
    apply continuous_iff_isClosed.mpr
    intro S cl
    have eq : d ⁻¹' S = (F.body ∩ f ⁻¹' S) ∪ ⋃ i, F.hole i '' (g i ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        change d x ∈ S at hx
        rcases F.cover x with h|⟨i,y,rfl⟩
        · exact .inl ⟨h,by rw [mem_preimage,← keep h]; exact hx⟩
        exact .inr (mem_iUnion.mpr ⟨i,y,by rw [mem_preimage,← inside]; exact hx,rfl⟩)
      rintro (⟨h,k⟩|h)
      · rw [mem_preimage,keep h]; exact k
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
      rw [mem_preimage,inside]; exact hy
    rw [eq]
    exact (F.closed.inter (cl.preimage cf)).union (isClosed_iUnion_of_finite
      (fun i => (F.emb i).continuous.isClosedMap _ (cl.preimage (emb i).continuous)))
  have unique {x y} (a : x ∈ F.body) (e : d x = d y) : x = y := by
    rw [keep a] at e
    rcases F.cover y with b|⟨i,z,rfl⟩
    · exact inj a b (e.trans (keep b))
    rcases disk_cases z with ⟨s,rfl⟩|hz
    · exact inj a ((F.edge i _).mpr ⟨s,rfl⟩) (e.trans ((inside i _).trans (seam i s)))
    exact (clean i _ hz ⟨_,a,e.trans (inside i _)⟩).elim
  have one : Injective d := by
    intro x y e
    rcases F.cover x with a|⟨i,z,rfl⟩
    · exact unique a e
    rcases F.cover y with b|⟨j,w,rfl⟩
    · exact (unique b e.symm).symm
    rw [inside,inside] at e
    by_cases eq : i = j
    · subst j
      exact congrArg (F.hole i) ((emb i).injective e)
    exact (Set.disjoint_left.mp (dis i j eq) (mem_range_self z) ⟨w,e.symm⟩).elim
  refine ⟨d,cd.isClosedEmbedding one,keep,inside,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases F.cover x with a|⟨i,z,rfl⟩
    · exact .inl ⟨x,a,(keep a).symm⟩
    exact .inr (mem_iUnion.mpr ⟨i,z,(inside i _).symm⟩)
  rintro (⟨x,a,rfl⟩|h)
  · exact ⟨x,keep a⟩
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp h
  exact ⟨_,inside i z⟩

end DiskFrame

/-- Pieces and strip data after reassigning the caps. Here U is the
allowed interior of the ambient manifold and C is the prescribed boundary. -/
structure SurgeryData (C : T → X) (U : Set X) where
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
  target : (Σ v, holes v) → V
  uniq : Injective target
  top : ∀ a, target a ≠ root
  strip : (Σ v, holes v) → T × I → X
  emb : ∀ a, IsEmbedding (strip a)
  apart : ∀ a b, a ≠ b → Disjoint (range (strip a)) (range (strip b))
  start : ∀ a s, strip a (s,0) = f a.1 ((frame a.1).hole a.2 (diskBoundary s))
  finish : ∀ a, range (fun s => strip a (s,1)) = range (f (target a) ∘ diskBoundary)
  contact : ∀ a v x, x ∈ range (strip a) → x ∈ f v '' (frame v).body →
    (v = a.1 ∧ ∃ s, strip a (s,0) = x) ∨
    (v = target a ∧ ∃ s, f (target a) (diskBoundary s) = x)
  boundary : ∀ s, f root (diskBoundary s) = C s
  allowed : ∀ v x, x ∈ f v '' (frame v).body → x ∈ range C ∪ U
  safe : ∀ a, range (strip a) ⊆ U

attribute [instance] SurgeryData.finite SurgeryData.small


namespace SurgeryData
section
omit [T2Space X]
variable {C : T → X} {U : Set X} (G : SurgeryData C U)

/-- Accessibility by a path of zero or more strips. -/
inductive Below (i : G.V) : G.V → Prop where
  | base : Below i i
  | next {j : G.V} (h : Below i j) (k : G.holes j) : Below i (G.target ⟨j,k⟩)

/-- No strip from the part accessible from i leads back to i. This is
automatic at the root and inherited across every strip. -/
def Fresh (i : G.V) : Prop :=
  ∀ a, G.Below i a.1 → G.target a ≠ i

def belowSet (i : G.V) : Finset G.V := by
  classical
  exact Finset.univ.filter (G.Below i)

@[simp] theorem below_mem (i j : G.V) : j ∈ G.belowSet i ↔ G.Below i j := by
  classical
  simp [belowSet]

variable {G} {i j k : G.V}

theorem Below.trans (h : G.Below i j) (g : G.Below j k) : G.Below i k := by
  induction g with
  | base => exact h
  | next _ a ih => exact ih.next a

theorem Below.last (h : G.Below i j) :
    j = i ∨ ∃ a, G.Below i a.1 ∧ G.target a = j := by
  cases h with
  | base => exact .inl rfl
  | @next k g a => exact .inr ⟨⟨k,a⟩,g,rfl⟩

theorem Below.child {a : Σ v, G.holes v} (h : G.Below (G.target a) j) :
    G.Below a.1 j :=
  (Below.next (G := G) .base a.2).trans h

theorem Fresh.no_return (hi : G.Fresh i) (a : G.holes i) :
    ¬ G.Below (G.target ⟨i,a⟩) i := by
  intro h
  rcases h.last with eq|⟨b,hb,eq⟩
  · exact hi ⟨i,a⟩ .base eq.symm
  exact hi b hb.child eq

theorem Fresh.child (hi : G.Fresh i) (a : G.holes i) :
    G.Fresh (G.target ⟨i,a⟩) := by
  intro b hb e
  have eq := G.uniq e
  subst b
  exact hi.no_return a hb

theorem Fresh.decrease (hi : G.Fresh i) (a : G.holes i) :
    (G.belowSet (G.target ⟨i,a⟩)).card < (G.belowSet i).card := by
  apply Finset.card_lt_card
  constructor
  · intro v hv
    exact (G.below_mem _ _).mpr ((G.below_mem _ _).mp hv).child
  intro sub
  exact hi.no_return a ((G.below_mem _ _).mp
    (sub ((G.below_mem _ _).mpr Below.base)))

/-- No two siblings can reach the same vertex. This concerns all
finite path lengths and does not require a previously chosen tree. -/
theorem Fresh.separate (hi : G.Fresh i) (a b : G.holes i) (ne : a ≠ b)
    (h : G.Below (G.target ⟨i,a⟩) j) (g : G.Below (G.target ⟨i,b⟩) j) : False := by
  induction h with
  | base =>
    rcases g.last with eq|⟨d,hd,eq⟩
    · exact ne (eq_of_heq (Sigma.mk.inj (G.uniq eq)).2)
    have he := G.uniq eq
    subst d
    exact hi.no_return b hd
  | @next v h l ih =>
    rcases g.last with eq|⟨d,hd,eq⟩
    · have ve : v = i := congrArg Sigma.fst (G.uniq eq)
      subst v
      exact hi.no_return a h
    have he := G.uniq eq
    subst d
    exact ih hd

variable (G)

def Patch (i : G.V) : Set X := G.f i '' (G.frame i).body

def Tile (i : G.V) : Set X :=
  G.Patch i ∪ ⋃ a : G.holes i, range (G.strip ⟨i,a⟩)

def subtree (i : G.V) : Set X := {x | ∃ v, G.Below i v ∧ x ∈ G.Tile v}

def branch (a : Σ v, G.holes v) : Set X :=
  range (G.strip a) ∪ G.subtree (G.target a)

variable {G}

theorem Below.subtree_subset (h : G.Below i j) : G.subtree j ⊆ G.subtree i := by
  rintro _ ⟨v,hv,m⟩
  exact ⟨v,h.trans hv,m⟩

variable (G)

theorem patch_sub (i : G.V) : G.Patch i ⊆ G.subtree i :=
  fun _ h => ⟨i,.base,.inl h⟩

theorem branch_sub (a : Σ v, G.holes v) : G.branch a ⊆ G.subtree a.1 := by
  rintro _ (h|⟨v,hv,m⟩)
  · exact ⟨a.1,.base,.inr (mem_iUnion.mpr ⟨a.2,h⟩)⟩
  exact ⟨v,hv.child,m⟩


/-- An individual patch meeting a subtree has its index in the subtree. -/
theorem patch_hits {i j : G.V} {x : X} (a : x ∈ G.Patch i) (b : x ∈ G.subtree j) :
    G.Below j i := by
  obtain ⟨v,hv,hit⟩ := b
  rcases hit with p|p
  · by_cases e : v = i
    · subst v
      exact hv
    exact (disjoint_left.mp (G.pairwise v i e) p a).elim
  obtain ⟨k,hk⟩ := mem_iUnion.mp p
  rcases G.contact ⟨v,k⟩ i x hk a with ⟨e,_⟩|⟨e,_⟩
  · rw [e]; exact hv
  rw [e]; exact hv.next k

theorem strip_hits {a : Σ v, G.holes v} {i : G.V} {x : X}
    (h : x ∈ range (G.strip a)) (b : x ∈ G.subtree i) :
    G.Below i a.1 ∨ (G.Below i (G.target a) ∧
      ∃ s, G.f (G.target a) (diskBoundary s) = x) := by
  obtain ⟨v,hv,hit⟩ := b
  rcases hit with p|p
  · rcases G.contact a v x h p with ⟨e,_⟩|⟨e,t⟩
    · subst v
      exact .inl hv
    subst v
    exact .inr ⟨hv,t⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp p
  by_cases eq : a = ⟨v,k⟩
  · subst a
    exact .inl hv
  exact (disjoint_left.mp (G.apart _ _ eq) h hk).elim

theorem common {i j : G.V} {x : X} (a : x ∈ G.subtree i) (b : x ∈ G.subtree j) :
    ∃ k, G.Below i k ∧ G.Below j k := by
  obtain ⟨v,hv,h⟩ := a
  rcases h with p|p
  · exact ⟨v,hv,G.patch_hits p b⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp p
  rcases G.strip_hits hk b with h|⟨h,_⟩
  · exact ⟨v,hv,h⟩
  exact ⟨_,hv.next k,h⟩

variable {G}

theorem Fresh.clear (hi : G.Fresh i) (a : G.holes i) :
    Disjoint (G.subtree (G.target ⟨i,a⟩)) (G.Patch i) :=
  disjoint_left.mpr fun _ m h => hi.no_return a (G.patch_hits h m)

theorem Fresh.sides (hi : G.Fresh i) (a : G.holes i) (s : T) (t : I) (ht : t ≠ 0) :
    G.strip ⟨i,a⟩ (s,t) ∉ G.Patch i := by
  intro h
  rcases G.contact ⟨i,a⟩ i _ (mem_range_self (s,t)) h with ⟨_,u,e⟩|⟨e,_⟩
  · exact ht (congrArg Prod.snd ((G.emb ⟨i,a⟩).injective e).symm)
  exact hi ⟨i,a⟩ .base e.symm

theorem Fresh.disjointStrip (hi : G.Fresh i) (a b : G.holes i) (ne : a ≠ b) :
    Disjoint (range (G.strip ⟨i,a⟩)) (G.subtree (G.target ⟨i,b⟩)) := by
  apply disjoint_left.mpr
  intro x h g
  rcases G.strip_hits h g with ha|⟨ha,_⟩
  · exact hi.no_return b ha
  exact hi.separate a b ne .base ha

theorem Fresh.disjointBranch (hi : G.Fresh i) (a b : G.holes i) (ne : a ≠ b) :
    Disjoint (G.branch ⟨i,a⟩) (G.branch ⟨i,b⟩) := by
  have neq : (⟨i,a⟩ : Σ v, G.holes v) ≠ ⟨i,b⟩ :=
    fun eq => ne (eq_of_heq (Sigma.mk.inj eq).2)
  unfold branch
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  refine ⟨⟨G.apart _ _ neq,hi.disjointStrip a b ne⟩,
    (hi.disjointStrip b a ne.symm).symm,disjoint_left.mpr ?_⟩
  intro _ h k
  obtain ⟨_,ha,hb⟩ := G.common h k
  exact hi.separate a b ne ha hb

variable (G)

theorem root_fresh : G.Fresh G.root := fun a _ => G.top a

end
variable {C : T → X} {U : Set X} (G : SurgeryData C U) {i : G.V}

/-- A filling in the indicated subtree carrying the parametrization
of the outside edge of the top piece. -/
def Capped (i : G.V) : Prop :=
  ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
    (∀ s, d (diskBoundary s) = G.f i (diskBoundary s)) ∧ range d ⊆ G.subtree i

variable {G}

theorem Fresh.plug (hi : G.Fresh i) (a : G.holes i)
    (h : G.Capped (G.target ⟨i,a⟩)) :
    ∃ d : StandardDisk → X, IsEmbedding d ∧
      (∀ s, d (diskBoundary s) = G.f i ((G.frame i).hole a (diskBoundary s))) ∧
      range d ⊆ G.branch ⟨i,a⟩ ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∉ G.Patch i := by
  let A := (⟨i,a⟩ : Σ v, G.holes v)
  obtain ⟨d,ed,bd,im⟩ := h
  have trace : range (fun s => G.strip A (s,1)) = range (d ∘ diskBoundary) := by
    rw [G.finish A]
    exact congrArg range (funext (fun s => (bd s).symm))
  have clean (z : StandardDisk) (hz : ‖z.val‖ < 1) : d z ∉ range (G.strip A) := by
    intro h
    rcases G.strip_hits h (im (mem_range_self z)) with back|⟨_,s,eq⟩
    · exact hi.no_return a back
    exact no_edge hz s (ed.injective ((bd s).trans eq))
  obtain ⟨g,eg,bg,ig,out⟩ := Crossing.join (G.emb A) ed.isEmbedding trace clean
    (hi.sides a) ((hi.clear a).mono_left im)
  exact ⟨g,eg,fun s => (bg s).trans (G.start A s),
    by rw [ig]; exact union_subset_union Subset.rfl im, out⟩

theorem Fresh.build (hi : G.Fresh i) (h : ∀ a : G.holes i, G.Capped (G.target ⟨i,a⟩)) :
    G.Capped i := by
  choose g e b s o using fun a => hi.plug a (h a)
  have sep (a l : G.holes i) (ne : a ≠ l) : Disjoint (range (g a)) (range (g l)) :=
    (hi.disjointBranch a l ne).mono (s a) (s l)
  obtain ⟨d,ed,keep,_,im⟩ := (G.frame i).fill (G.cf i) (G.inj i) g e b o sep
  refine ⟨d,ed,fun t => keep ((G.frame i).outside t),?_⟩
  rw [im]
  exact union_subset (G.patch_sub i)
    (iUnion_subset fun a => (s a).trans (G.branch_sub ⟨i,a⟩))

/-- Strong induction on the number of accessible pieces. Rewiring can
produce cycles. They never occur in the component being assembled. -/
theorem Fresh.cap (hi : G.Fresh i) : G.Capped i := by
  generalize eq : (G.belowSet i).card = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    exact hi.build fun a => ih _ ((hi.decrease a).trans_eq eq) (hi.child a) rfl

variable (G)

include G in
/-- The entire finite surgery, relative to the original outside edge.
Every point of the new disk lies on an original retained piece or on a
joining strip. No assumption of a connected or acyclic rewiring is made. -/
theorem resolve : ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
    (∀ s, d (diskBoundary s) = C s) ∧
    ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U := by
  obtain ⟨d,ed,bd,im⟩ := G.root_fresh.cap
  have edge (s) := (bd s).trans (G.boundary s)
  refine ⟨d,ed,edge,?_⟩
  intro z hz
  obtain ⟨v,_,h⟩ := im (mem_range_self z)
  rcases h with p|p
  · rcases G.allowed v _ p with ⟨s,eq⟩|m
    · exact (no_edge hz s (ed.injective ((edge s).trans eq))).elim
    exact m
  obtain ⟨a,h⟩ := mem_iUnion.mp p
  exact G.safe ⟨v,a⟩ h

end SurgeryData
end
end WeakSakuma
end

module

public import Exchange

/-!
# Resolving a disjoint pair in a product neighborhood

Only the geometry of the retained pieces enters the construction. The
deleted parts of the old disk need no regularity. Each new strip spans the
two appropriate midpoint rays in a square transverse to the double curve.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

namespace Crossing

def lo (t : I) : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def hi (t : I) : I := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def north (p : T × I) : T × I × I := (p.1,lo p.2,hi p.2)
def east (p : T × I) : T × I × I := (p.1,hi p.2,lo p.2)

theorem strips :
    IsEmbedding north ∧ IsEmbedding east ∧ Disjoint (range north) (range east) := by
  have l : Continuous lo := (continuous_subtype_val.div_const (2:ℝ)).subtype_mk _
  have h : Continuous hi :=
    ((continuous_const.add continuous_subtype_val).div_const (2:ℝ)).subtype_mk _
  have one : Injective lo := by
    intro x y e
    have s : x.val/2 = y.val/2 := congrArg Subtype.val e
    exact Subtype.ext (by linarith)
  refine ⟨?_,?_,?_⟩
  · have c : Continuous north :=
      continuous_fst.prodMk ((l.comp continuous_snd).prodMk (h.comp continuous_snd))
    exact (c.isClosedEmbedding (fun _ _ e => Prod.ext (congrArg (@Prod.fst T (I × I)) e)
      (one (congrArg (fun z => z.2.1) e)))).isEmbedding
  · have c : Continuous east :=
      continuous_fst.prodMk ((h.comp continuous_snd).prodMk (l.comp continuous_snd))
    exact (c.isClosedEmbedding (fun _ _ e => Prod.ext (congrArg (@Prod.fst T (I × I)) e)
      (one (congrArg (fun z => z.2.2) e)))).isEmbedding
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,eq⟩
  have a : (1+q.2.val)/2 = p.2.val/2 := congrArg (fun z => z.2.1.val) eq
  have b : q.2.val/2 = (1+p.2.val)/2 := congrArg (fun z => z.2.2.val) eq
  linarith

/-- A single strip and its assigned cap. The image is exactly their
union and the interior avoids all of the old retained surface. -/
theorem join {A : T × I → X} {P : StandardDisk → X} {S : Set X}
    (a : IsEmbedding A) (p : IsEmbedding P)
    (trace : range (fun s => A (s,1)) = range (P ∘ diskBoundary))
    (clear : ∀ z : StandardDisk, ‖z.val‖ < 1 → P z ∉ range A)
    (outside : ∀ s t, t ≠ 0 → A (s,t) ∉ S)
    (cap : Disjoint (range P) S) :
    ∃ g : StandardDisk → X, IsEmbedding g ∧ (∀ s, g (diskBoundary s) = A (s,0)) ∧
      range g = range A ∪ range P ∧ ∀ z : StandardDisk, ‖z.val‖ < 1 → g z ∉ S := by
  obtain ⟨g,eg,bg,im⟩ := splice_cap a p trace clear
  refine ⟨g,eg.isEmbedding,bg,im,?_⟩
  intro z hz
  have mem : g z ∈ range A ∪ range P := im ▸ mem_range_self z
  rcases mem with ⟨⟨s,t⟩,eq⟩|m
  · by_cases e : t = 0
    · subst t
      have atEdge : diskBoundary s = z := eg.injective ((bg s).trans eq)
      rw [← atEdge,diskBoundary,diskPoint_norm] at hz
      simp at hz
    rw [← eq]
    exact outside s t e
  exact Set.disjoint_left.mp cap m

omit [TopologicalSpace X] [T2Space X] in
/-- The interior of a cap is off the product and its boundary is on
one strip, so the entire cap is disjoint from the other strip. -/
theorem cap_clear {A B : T × I → X} {P : StandardDisk → X}
    (trace : range (fun s => A (s,1)) = range (P ∘ diskBoundary))
    (sep : Disjoint (range A) (range B))
    (c : ∀ z : StandardDisk, ‖z.val‖ < 1 → P z ∉ range B) :
    Disjoint (range P) (range B) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩
  rcases disk_cases x with ⟨s,rfl⟩|h
  · have e : P (diskBoundary s) ∈ range (fun t => A (t,1)) := by
      rw [trace]; exact ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := e
    exact Set.disjoint_left.mp sep ⟨(t,1),ht⟩
  exact c x h

end Crossing
open Crossing

/-- Two disjoint source holes. P is the cap at the right midpoint and
Q is the cap at the top. The new disk keeps precisely the remainder,
the two exchanged caps and the explicit diagonal strips. -/
theorem TwoHoles.exchange (K : TwoHoles)
    {f P Q : StandardDisk → X} {J : T × I × I → X}
    (cf : Continuous f) (inj : InjOn f K.A)
    (chart : IsEmbedding J) (p : IsEmbedding P) (q : IsEmbedding Q)
    (left : ∀ s, f (K.l (diskBoundary s)) = J (north (s,0)))
    (bottom : ∀ s, f (K.r (diskBoundary s)) = J (east (s,0)))
    (right : range (fun s => J (east (s,1))) = range (P ∘ diskBoundary))
    (top : range (fun s => J (north (s,1))) = range (Q ∘ diskBoundary))
    (cp : ∀ z : StandardDisk, ‖z.val‖ < 1 → P z ∉ range J)
    (cq : ∀ z : StandardDisk, ‖z.val‖ < 1 → Q z ∉ range J)
    (sides : ∀ s t, t ≠ 0 →
      J (north (s,t)) ∉ f '' K.A ∧ J (east (s,t)) ∉ f '' K.A)
    (pc : Disjoint (range P) (f '' K.A)) (qc : Disjoint (range Q) (f '' K.A))
    (caps : Disjoint (range P) (range Q)) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ EqOn d f K.A ∧
      (∀ s, d (diskBoundary s) = f (diskBoundary s)) ∧
      range d = f '' K.A ∪ (range (J ∘ north) ∪ range Q) ∪
        (range (J ∘ east) ∪ range P) := by
  obtain ⟨n,e,dis⟩ := strips
  have sep : Disjoint (range (J ∘ north)) (range (J ∘ east)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    exact Set.disjoint_left.mp dis (mem_range_self x) ⟨y,chart.injective eq⟩
  have sub (A : T × I → T × I × I) : range (J ∘ A) ⊆ range J := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨g,eg,bg,ig,dg⟩ := Crossing.join (chart.comp n) q top
    (fun z h m => cq z h (sub north m)) (fun s t h => (sides s t h).1) qc
  obtain ⟨h,eh,bh,ih,dh⟩ := Crossing.join (chart.comp e) p right
    (fun z hz m => cp z hz (sub east m)) (fun s t hz => (sides s t hz).2) pc
  have sp := cap_clear (A := J ∘ east) right sep.symm (fun z hz m => cp z hz (sub north m))
  have sq := cap_clear (A := J ∘ north) top sep (fun z hz m => cq z hz (sub east m))
  have apart : Disjoint (range g) (range h) := by
    rw [ig,ih,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨sep,sp.symm⟩,sq,caps.symm⟩
  obtain ⟨d,emb,keep,_,_,im⟩ := K.insert_caps cf inj eg eh
    (fun s => (bg s).trans (left s).symm) (fun s => (bh s).trans (bottom s).symm)
    dg dh apart
  rw [ig,ih] at im
  exact ⟨d,emb,keep,fun s => keep (K.outer s),im⟩

end
end WeakSakuma
end


/-!
# Local Euclidean coordinates along the lifted disk

The projection is locally injective everywhere. Through points of the
original graph there are sections on entire balls. Combining these gives
open coordinate neighborhoods with transition maps equal to the identity.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower
noncomputable section

theorem local_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → Z} (cf : Continuous f) (hf : IsLocallyInjective f)
    (hg : IsLocallyInjective g) : IsLocallyInjective (g ∘ f) := by
  intro x
  obtain ⟨V,op,hv,iv⟩ := hg (f x)
  obtain ⟨U,ou,hu,iu⟩ := hf x
  exact ⟨U ∩ f ⁻¹' V,ou.inter (op.preimage cf),⟨hu,hv⟩,
    fun _ a _ b eq => iu a.1 b.1 (iv a.2 b.2 eq)⟩

theorem projection_local {D : Type} [TopologicalSpace D] {A B : Stage D}
    {j : ℕ} {rule : ∀ S : Stage D, ConnectedCover S.X → Prop}
    (t : Chain (Move Full rule) A B j) :
    ∃ r : Projection A B, IsLocallyInjective r.q := by
  induction t with
  | nil =>
    exact ⟨⟨id,continuous_id,fun _ => rfl⟩,fun x => ⟨univ,isOpen_univ,mem_univ x,injOn_id _⟩⟩
  | cons h _ ih =>
    obtain ⟨_,_,p,_,k,ck,ik,eq⟩ := h
    obtain ⟨r,lr⟩ := ih
    exact ⟨⟨p.q ∘ k ∘ r.q,p.cov.continuous.comp (ck.comp r.cont),
      fun x => (congrArg (p.q ∘ k) (r.proj x)).trans (eq x)⟩,
      local_comp (f := k ∘ r.q) (g := p.q) (ck.comp r.cont) (lr.comp_left ik) p.cov.isLocalHomeomorph.isLocallyInjective⟩

theorem local_image {D : Type} [TopologicalSpace D] {A B : Stage D}
    {j : ℕ} {rule : ∀ S : Stage D, ConnectedCover S.X → Prop}
    (t : Chain (Move Full rule) (imageStage A) B j) (full : Full B)
    (r : Projection A B) : IsLocallyInjective r.q := by
  obtain ⟨q,h⟩ := projection_local t
  have eq : r.q = Subtype.val ∘ q.q := by
    funext y
    obtain ⟨z,rfl⟩ := full y
    exact (r.proj z).trans (congrArg Subtype.val (q.proj z)).symm
  rw [eq]
  exact h.comp_left Subtype.val_injective

/-- A locally injective map with a local section is a local
homeomorphism at the value of that section. -/
theorem chart_at_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (cq : Continuous q) (iq : IsLocallyInjective q)
    {V : Set Y} {s : V → X} (cs : Continuous s) (sec : ∀ y, q (s y) = y.val)
    (y : V) (hy : y.val ∈ interior V) :
    ∃ e : OpenPartialHomeomorph X Y, s y ∈ e.source ∧ q = e := by
  obtain ⟨W,op,mem,inj⟩ := iq (s y)
  let u := extend (fun v : V => v.val) s (fun _ => s y)
  have same (v : V) : u v.val = s v := Subtype.val_injective.extend_apply _ _ _
  have cu : ContinuousOn u V := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show V.domRestrict u = s from funext same]
    exact cs
  let T := interior V ∩ u ⁻¹' W
  have ot : IsOpen T := (cu.mono interior_subset).isOpen_inter_preimage isOpen_interior op
  have eq (v) (hv : v ∈ T) : q (u v) = v := by
    let w : V := ⟨v,interior_subset hv.1⟩
    exact (congrArg q (same w)).trans (sec w)
  have ht : y.val ∈ T := ⟨hy,by rw [mem_preimage,same]; exact mem⟩
  let e : OpenPartialHomeomorph X Y := {
    toFun := q
    invFun := u
    source := W ∩ q ⁻¹' T
    target := T
    map_source' := fun _ h => h.2
    map_target' := fun v h => ⟨h.2,by rw [mem_preimage,eq v h]; exact h⟩
    left_inv' := fun x h => inj (show u (q x) ∈ W from (show q x ∈ T from h.2).2) h.1 (eq _ h.2)
    right_inv' := fun v h => eq v h
    open_source := op.inter (ot.preimage cq)
    open_target := ot
    continuousOn_toFun := cq.continuousOn
    continuousOn_invFun := cu.mono (fun _ h => interior_subset h.1) }
  exact ⟨e,⟨mem,by rw [mem_preimage,sec]; exact ht⟩,rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : StandardDisk → E} {n j : ℕ} {L : Carrier f n} {B : Stage ↥L.block} {U : Set E}

/-- The top space is locally Euclidean along the lift. It can have
other points at which no manifold assertion has been established. -/
theorem Carrier.Last.charts (h : L.Last B j U) :
    ∃ r : Projection L.stage B, IsLocallyInjective r.q ∧ (∀ x, r.q x ∈ U) ∧
      (∀ z, r.q (B.f (L.graph z)) = f z) ∧
      IsLocalHomeomorphOn r.q (range (B.f ∘ L.graph)) := by
  obtain ⟨r,inside,proj,loc⟩ := h.projection
  have li := local_image h.chain h.full r
  refine ⟨r,li,inside,proj,?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨i,hi,s,cs,sec,x,hx,eq⟩ := loc z
  rw [comp_apply,← eq]
  apply chart_at_section r.cont li cs sec x
  rw [hx]
  exact hi

end
end WeakSakuma
end


/-!
# Signed winding one in three-space

The main theorem is an equivalence. Its right side records a continuous
disk with a protected collar, together with a compact connected space
above any chosen open neighborhood. The projection is locally injective
and gives actual coordinate charts at every point of the lifted disk.
The auxiliary space has no connected double cover.

There is no assertion of an embedded interior in this equivalence.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section

abbrev R3 := ℝ × ℝ × ℝ

theorem r3_dim : 3 ≤ Module.finrank ℝ R3 := by norm_num [R3]

def HasTerminalLift (f : StandardDisk → R3) (U : Set R3) : Prop :=
  ∃ (n : ℕ) (L : Carrier f n) (B : Stage ↥L.block) (j : ℕ),
    L.Last B j U ∧ CompactSpace B.X ∧ ConnectedSpace B.X ∧
    ∃ (g : StandardDisk → B.X) (q : B.X → R3),
      Continuous g ∧ Continuous q ∧ range q ⊆ U ∧ q ∘ g = f ∧
      IsLocallyInjective q ∧ IsLocalHomeomorphOn q (range g) ∧
      IsClosedEmbedding (g ∘ diskBoundary) ∧
      ∀ z w, 1/2 < ‖z.val‖ → g z = g w → z = w

variable {F : Domain → R3}

theorem lift_of_proper {m : ℤ} {f : StandardDisk → R3} (h : ProperMap F m f)
    (e : IsClosedEmbedding (slope F m)) {U : Set R3} (op : IsOpen U) (sub : range f ⊆ U) :
    HasTerminalLift f U := by
  obtain ⟨n,L,B,j,last⟩ := continuous_tower h.cont op sub
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI : ContractibleSpace ↥L.block := L.contractible h.cont
  obtain ⟨r,li,inside,eq,coord⟩ := last.charts
  refine ⟨n,L,B,j,last,last.full.compact,Function.Surjective.connectedSpace last.full B.cf,
    B.f ∘ L.graph,r.q,last.disk,r.cont,?_,funext eq,li,coord,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact inside x
  · have c : Continuous diskBoundary :=
      diskPoint_spans.1.comp (continuous_id.prodMk continuous_const)
    apply (last.disk.comp c).isClosedEmbedding
    intro s t st
    apply e.injective
    exact (h.boundary s).symm.trans ((eq _).symm.trans
      ((congrArg r.q st).trans ((eq _).trans (h.boundary t))))
  exact fun z w hz zw => h.isolated z w hz ((eq _).symm.trans ((congrArg r.q zw).trans (eq _)))

/-- The compactified hypothesis gives an ordinary disk that lifts
unchanged through a finite tower in every prescribed open neighborhood.
Conversely the disk alone recovers the original signed condition. -/
theorem winding_one_three_space (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    TotalOne (OnePoint.some ∘ F) ↔
    ∃ (m : ℤ) (f : StandardDisk → R3), IsClosedEmbedding (slope F m) ∧
      ProperMap F m f ∧
      (∀ U : Set R3, IsOpen U → range f ⊆ U → HasTerminalLift f U) ∧
      HasTerminalLift f (core F)ᶜ := by
  constructor
  · intro total
    obtain ⟨m,f,emb,h,n,L,B,j,last,_⟩ := winding_one_tower r3_dim cf hi ho total
    have sub : range f ⊆ (core F)ᶜ := by
      obtain ⟨r,inside,eq,_⟩ := last.projection
      rintro _ ⟨z,rfl⟩
      rw [← eq]
      exact inside _
    exact ⟨m,f,emb,h,fun _ => lift_of_proper h emb,
      lift_of_proper h emb (compact_core cf).isClosed.isOpen_compl sub⟩
  rintro ⟨m,f,emb,h,_⟩
  exact (winding_one_disk r3_dim cf hi ho).mpr ⟨m,emb,f,h⟩

/-- A single successful replacement suffices. There is no universal
disk replacement hypothesis in this step. -/
theorem core_of_one_disk (cf : Continuous F) (hi : InjOn F DoubleTube)
    {m : ℤ} {f : StandardDisk → R3} (h : ProperMap F m f)
    {d : StandardDisk → R3} (hd : IsEmbedding d)
    (bd : ∀ s, d (diskBoundary s) = f (diskBoundary s))
    (out : ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∉ F '' Tube) :
    ∃ g : StandardDisk → R3, IsClosedEmbedding g ∧ ∀ s, g (diskBoundary s) = F (s,0) := by
  have same : tubeBlock = Tube := by ext p; simp [tubeBlock,Tube,Metric.mem_closedBall]
  obtain ⟨g,hg,bg,_⟩ := standard_core_disk F rim m cf.continuousOn
    (by rw [same]; exact unit_inj F hi) rim_cont rim_norm hd
    (fun s => (bd s).trans (h.boundary s)) (by rw [same]; exact out)
  exact ⟨g,hg,bg⟩

end
end WeakSakuma
end


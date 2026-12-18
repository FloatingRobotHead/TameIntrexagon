module

public import Foundations
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

section
/-! ## Recognition -/

/-!
# The cut and peel induction for bounded surfaces

The objects P carry actual surface data, with a two-skeleton for counting.
The local hypotheses specify which chord cuts and triangle removals exist.
Neither requires that the input or output be a disk. The induction first
produces a derivation tree independently of any topological interpretation.
The last step interprets the tree using the triangle and two gluing lemmas.
-/

namespace WeakSakuma.Terminal

namespace Skeleton
variable (S : Skeleton)

/-- The endpoints of the edges with a single incident face. -/
def BoundaryVertex (v : Fin S.v) : Prop :=
  ∃ (a : Fin S.e) (t : Fin S.f), S.d₁ (atom a) = atom t ∧
    (S.left a = v ∨ S.right a = v)

/-- An interior edge with both endpoints on the boundary. -/
def Chord (a : Fin S.e) : Prop :=
  (¬ ∃ t, S.d₁ (atom a) = atom t) ∧
  S.BoundaryVertex (S.left a) ∧ S.BoundaryVertex (S.right a)

/-- A corner off the boundary, witnessed by a side of this face. -/
def FreeCorner (t : Fin S.f) : Prop :=
  ∃ a : Fin S.e, S.d₁ (atom a) t ≠ 0 ∧
    (¬ S.BoundaryVertex (S.left a) ∨ ¬ S.BoundaryVertex (S.right a))

theorem isolated_step {t : Fin S.f}
    (isolated : ∀ a, S.d₁ (atom a) t ≠ 0 → ∃ u, S.d₁ (atom a) = atom u)
    {i j : Fin S.f} (step : Across S.d₁ i j) (hi : i = t) : j = t := by
  subst i
  by_contra ne
  obtain ⟨a,ha⟩ := step
  have at_t : S.d₁ (atom a) t ≠ 0 := by
    rw [ha]
    simp [atom,Pi.basisFun_apply,Ne.symm ne]
  have at_j : S.d₁ (atom a) j ≠ 0 := by
    rw [ha]
    simp [atom,Pi.basisFun_apply,ne]
  obtain ⟨u,hu⟩ := isolated a at_t
  have tu : t = u := by
    by_contra nt
    rw [hu] at at_t
    simp [atom,Pi.basisFun_apply,nt] at at_t
  rw [hu,← tu] at at_j
  simp [atom,Pi.basisFun_apply,ne] at at_j

/-- In the chordless case, a wholly boundary triangle is isolated
in the dual graph, hence it is the only face. -/
theorem one_or_free (h : S.Surface) (no : ¬ ∃ a, S.Chord a) (t : Fin S.f) :
    S.f = 1 ∨ S.FreeCorner t := by
  by_cases free : S.FreeCorner t
  · exact Or.inr free
  left
  have isolated (a) (ha : S.d₁ (atom a) t ≠ 0) : ∃ u, S.d₁ (atom a) = atom u := by
    by_contra interior
    exact no ⟨a, interior,
      Classical.byContradiction fun n => free ⟨a,ha,Or.inl n⟩,
      Classical.byContradiction fun n => free ⟨a,ha,Or.inr n⟩⟩
  obtain ⟨r,paths⟩ := h.faces
  have all (j : Fin S.f) : r = t ↔ j = t := by
    have path := paths j
    induction path with
    | refl => rfl
    | tail _ step ih =>
      refine ih.trans ⟨S.isolated_step isolated step,S.isolated_step isolated ?_⟩
      obtain ⟨a,ha⟩ := step
      exact ⟨a,ha.trans (add_comm _ _)⟩
  have pos := t.isLt
  by_contra many
  obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin S.f) by rw [Fintype.card_fin]; omega) t
  exact ne ((all j).mp ((all t).mpr rfl))

end Skeleton

variable {P : Type}

/-- Cutting duplicates two endpoints and one edge, and loses no faces.
Each component touches one of the two copies of the chord. -/
structure ChordCut (sk : P → Skeleton) (p : P) where
  n : ℕ
  pieces : Fin n → P
  contact : Fin 2 → Fin n
  touched : Function.Surjective contact
  vertices : (∑ i, ((sk (pieces i)).v : ℤ)) = (sk p).v + (2 : ℤ)
  edges : (∑ i, ((sk (pieces i)).e : ℤ)) = (sk p).e + (1 : ℤ)
  faces : (∑ i, (sk (pieces i)).f) = (sk p).f

/-- The two relations refer to geometric attachments. The count laws
required of a chord cut or deletion are separate from the relations. -/
structure Rules (P : Type) where
  sk : P → Skeleton
  surface : ∀ p, (sk p).Surface
  boundary : ∀ p, (sk p).HasBoundary
  split : ∀ p, Fin (sk p).e → ChordCut sk p → Prop
  peel : ∀ p, Fin (sk p).e → Fin (sk p).f → P → Prop
  cut_chord : ∀ p a, (sk p).Chord a → ∃ C, split p a C
  remove : ∀ p a t, (¬ ∃ e, (sk p).Chord e) →
    (sk p).d₁ (atom a) = atom t → (sk p).FreeCorner t →
    ∃ q, peel p a t q ∧ (sk q).v = (sk p).v ∧
      (sk q).e + 1 = (sk p).e ∧ (sk q).f + 1 = (sk p).f

namespace Rules
variable (R : Rules P)

/-- The two copies lie on different components. Each component has
characteristic one and strictly fewer triangles than the original. -/
theorem split_count {p : P} (one : (R.sk p).chi = 1) (C : ChordCut R.sk p) :
    C.n = 2 ∧ ∀ i, (R.sk (C.pieces i)).chi = 1 ∧
      (R.sk (C.pieces i)).f < (R.sk p).f := by
  have sides : C.n ≤ 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective C.contact C.touched
  have sum : ∑ i, (R.sk (C.pieces i)).chi = 2 := by
    have hf : (∑ i, ((R.sk (C.pieces i)).f : ℤ)) = (R.sk p).f := by
      exact_mod_cast C.faces
    unfold Skeleton.chi at one ⊢
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,C.vertices,C.edges,hf]
    omega
  have le (i) := (R.sk (C.pieces i)).cut_surface_bound (R.surface _) (R.boundary _)
  have pair : C.n = 2 := by
    have bound : ∑ i, (R.sk (C.pieces i)).chi ≤ ∑ _ : Fin C.n, (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => le i)
    simp only [sum, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at bound
    omega
  refine ⟨pair,fun i => ⟨?_,?_⟩⟩
  · apply (le i).eq_of_not_lt
    intro lt
    have strict : ∑ i, (R.sk (C.pieces i)).chi < ∑ _ : Fin C.n, (1 : ℤ) :=
      Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ i,lt⟩
    simp only [sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one] at strict
    omega
  obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin C.n) by rw [Fintype.card_fin,pair]; decide) i
  obtain ⟨_,t,_⟩ := R.boundary (C.pieces j)
  rw [← C.faces]
  exact Finset.single_lt_sum (f := fun k => (R.sk (C.pieces k)).f) ne (Finset.mem_univ _) (Finset.mem_univ _)
    (lt_of_le_of_lt (Nat.zero_le _) t.isLt) (fun _ _ _ => Nat.zero_le _)

/-- A finite derivation by gluing triangles and pairs of smaller disks.
No topological predicate appears in the definition. -/
inductive Derivation : P → Prop where
  | triangle {p} (single : (R.sk p).f = 1) : Derivation p
  | join {p a C} (chord : (R.sk p).Chord a) (cut : R.split p a C)
      (pair : C.n = 2) (children : ∀ i, Derivation (C.pieces i)) : Derivation p
  | attach {p a t q} (edge : (R.sk p).d₁ (atom a) = atom t)
      (corner : (R.sk p).FreeCorner t) (part : R.peel p a t q)
      (child : Derivation q) : Derivation p

/-- Removing one face and one edge preserves Euler characteristic. -/
theorem peel_count (p q : P) (one : (R.sk p).chi = 1)
    (v : (R.sk q).v = (R.sk p).v) (e : (R.sk q).e + 1 = (R.sk p).e)
    (f : (R.sk q).f + 1 = (R.sk p).f) :
    (R.sk q).chi = 1 ∧ (R.sk q).f < (R.sk p).f := by
  unfold Skeleton.chi at one ⊢
  omega

/-- Strong induction on the number of triangles. The chordless case
uses a boundary edge supplied by the incidence matrix. -/
theorem recognize (p : P) (one : (R.sk p).chi = 1) : R.Derivation p := by
  generalize h : (R.sk p).f = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases existsChord : ∃ a, (R.sk p).Chord a
    · obtain ⟨a,chord⟩ := existsChord
      obtain ⟨C,cut⟩ := R.cut_chord p a chord
      obtain ⟨pair,children⟩ := R.split_count one C
      refine .join chord cut pair (fun i => ?_)
      obtain ⟨eq,smaller⟩ := children i
      exact ih _ (smaller.trans_eq h) _ eq rfl
    obtain ⟨a,t,edge⟩ := R.boundary p
    rcases (R.sk p).one_or_free (R.surface p) existsChord t with single|free
    · exact .triangle single
    obtain ⟨q,part,v,e,f⟩ := R.remove p a t existsChord edge free
    obtain ⟨eq,smaller⟩ := R.peel_count p q one v e f
    exact .attach edge free part (ih _ (smaller.trans_eq h) _ eq rfl)

/-- The three independent PL inputs needed to interpret a derivation:
one triangle, gluing along a shared edge, and reattaching a triangle
along its two retained sides. -/
structure Gluing (disk : P → Prop) : Prop where
  triangle : ∀ p, (R.sk p).f = 1 → disk p
  edge : ∀ p a C, (R.sk p).Chord a → R.split p a C → C.n = 2 →
    (∀ i, disk (C.pieces i)) → disk p
  arc : ∀ p a t q, (R.sk p).d₁ (atom a) = atom t → (R.sk p).FreeCorner t →
    R.peel p a t q → disk q → disk p

theorem disk {isDisk : P → Prop} (G : R.Gluing isDisk) (p : P)
    (one : (R.sk p).chi = 1) : isDisk p := by
  have tree := R.recognize p one
  clear one
  induction tree with
  | triangle single => exact G.triangle _ single
  | join chord cut pair _ ih => exact G.edge _ _ _ chord cut pair ih
  | attach edge corner part _ ih => exact G.arc _ _ _ _ edge corner part ih

/-- Apply disk recognition to the sides of a cut along a circle. -/
theorem cut_disks {isDisk : P → Prop} (G : R.Gluing isDisk) {S : Skeleton}
    (C : S.Cut) (p : Fin C.n → P) (models : ∀ i, R.sk (p i) = C.pieces i)
    (two : S.chi = 2) : C.n = 2 ∧ ∀ i, isDisk (p i) := by
  obtain ⟨pair,one⟩ := S.cut_count two C
  exact ⟨pair,fun i => R.disk G _ (by rw [models]; exact one i)⟩

end Rules
end WeakSakuma.Terminal

end

section
/-! ## Infinity -/

/-!
# Passing from the compactified complement to ordinary space

Choose a chart missing a point of the core. In that chart infinity is a
single point. Translate a finite triangular approximation to miss it and
reattach the unchanged original boundary. The argument works for every
nonempty compact obstacle in dimension at least three.
-/
namespace WeakSakuma
open Set Topology Radial
open scoped OnePoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fills_off_infinity (dim : 3 ≤ Module.finrank ℝ E)
    {K : Set E} (hc : IsCompact K) (hne : K.Nonempty)
    {v : I → ↥((OnePoint.some '' K)ᶜ)} (hv : Fills v)
    (miss : ∀ t, (v t).val ≠ ∞) :
    ∃ w : I → ↥(Kᶜ), (∀ t, ((w t).val : OnePoint E) = (v t).val) ∧ Fills w := by
  obtain ⟨a,ha⟩ := hne
  let D := ({(a : OnePoint E)}ᶜ : Set (OnePoint E))
  let e : D ≃ₜ E := puncture a
  let U := (fun z => (e.symm z).val) ⁻¹' (OnePoint.some '' K)ᶜ
  have openU : IsOpen U := (hc.image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    e.symm.continuous.subtype_val
  let b : ↥((OnePoint.some '' K)ᶜ) → D :=
    fun x => ⟨x.val,fun h => x.property ⟨a,ha,(show x.val = (a : OnePoint E) from h).symm⟩⟩
  have cb : Continuous b := continuous_subtype_val.subtype_mk _
  have mem (x) : e (b x) ∈ U := by
    change (e.symm (e (b x))).val ∈ (OnePoint.some '' K)ᶜ
    rw [e.symm_apply_apply]
    exact x.property
  let j (x) : U := ⟨e (b x),mem x⟩
  have cj : Continuous j := (e.continuous.comp cb).subtype_mk _
  let q : D := ⟨∞,OnePoint.infty_ne_coe a⟩
  let p := e q
  have ne (t) : (j (v t)).val ≠ p :=
    fun eq => miss t (congrArg Subtype.val (e.injective eq))
  let w (t) := (⟨(j (v t)).val,(j (v t)).property,ne t⟩ : ↥(U \ {p}))
  have hw : Fills w := Fills.avoid_point dim openU (hv.map cj) p ne
  have finite (y : ↥(U \ {p})) : (e.symm y.val).val ≠ ∞ := by
    intro h
    have eq : e.symm y.val = q := Subtype.ext h
    exact y.property.2 ((e.apply_symm_apply _).symm.trans (congrArg e eq))
  choose g hg using fun y => OnePoint.ne_infty_iff_exists.mp (finite y)
  have cg : Continuous g := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    rw [show OnePoint.some ∘ g = (fun y => (e.symm y.val).val) from funext hg]
    exact (e.symm.continuous.comp continuous_subtype_val).subtype_val
  have memg (y) : g y ∈ Kᶜ := fun h => y.property.1 ⟨g y,h,hg y⟩
  refine ⟨_,?_,hw.map (cg.subtype_mk memg)⟩
  intro t
  exact (hg (w t)).trans (congrArg Subtype.val (e.symm_apply_apply (b (v t))))

variable {F : Domain → E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem compact_core (cf : Continuous F) : IsCompact (core F) := by
  have eq : core F = range (fun s : T => F (s,0)) := by
    ext x
    constructor
    · rintro ⟨⟨s,w⟩,hw,rfl⟩
      change w = 0 at hw
      exact ⟨s,by rw [hw]⟩
    rintro ⟨s,rfl⟩
    exact ⟨(s,0),rfl,rfl⟩
  rw [eq]
  exact isCompact_range (cf.comp (continuous_id.prodMk continuous_const))

theorem winding_compactification (dim : 3 ≤ Module.finrank ℝ E) (cf : Continuous F)
    (n : ℤ) : ExteriorWinding (OnePoint.some ∘ F) n ↔ ExteriorWinding F n := by
  have coreEq : core (OnePoint.some ∘ F) = OnePoint.some '' core F := (image_image (@OnePoint.some E) F {p | p.2 = 0}).symm
  unfold ExteriorWinding
  rw [coreEq]
  constructor
  · rintro ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩
    obtain ⟨w,hw,fill'⟩ := fills_off_infinity dim (compact_core cf)
      ⟨F (0,0),(0,0),rfl,rfl⟩ fill (fun t => by rw [hv]; exact OnePoint.coe_ne_infty _)
    exact ⟨u,a,cu,eu,hu,ca,ha,na,w,
      fun t => OnePoint.coe_injective ((hw t).trans (hv t)),fill'⟩
  rintro ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩
  have mem (x : ↥((core F)ᶜ)) : (x.val : OnePoint E) ∈ (OnePoint.some '' core F)ᶜ := by
    rintro ⟨y,hy,eq⟩
    exact x.property (OnePoint.coe_injective eq ▸ hy)
  exact ⟨u,a,cu,eu,hu,ca,ha,na,_,fun t => congrArg OnePoint.some (hv t),
    fill.map ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk mem)⟩

theorem total_compactification (dim : 3 ≤ Module.finrank ℝ E) (cf : Continuous F) :
    TotalOne (OnePoint.some ∘ F) ↔ TotalOne F := by
  simp only [TotalOne,winding_compactification dim cf]

/-- The input contractions can visit infinity. The resulting proper
disk with embedded collar lies entirely in ordinary space. -/
theorem winding_one_disk (dim : 3 ≤ Module.finrank ℝ E) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    TotalOne (OnePoint.some ∘ F) ↔ ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧
      ∃ f : StandardDisk → E, ProperMap F m f :=
  (total_compactification dim cf).trans (signed_iff_disk cf hi ho)

theorem compactified_core_disk (dim : 3 ≤ Module.finrank ℝ E) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (total : TotalOne (OnePoint.some ∘ F)) (replaceDisk : SlopeReplacement F) :
    ∃ g : StandardDisk → E, IsClosedEmbedding g ∧ ∀ s, g (diskBoundary s) = F (s,0) :=
  core_disk_of_replacement cf hi ho ((total_compactification dim cf).mp total) replaceDisk

end
end WeakSakuma

end

section
/-! ## Carrier -/

/-!
# A finite tower for a continuous disk

Surround the graph, not the image. Use finitely many products of convex
patches on the source disk and small convex sets in the target. Each
fiber of their union is star-shaped around the actual value of the map.
This lets us lift the entire union and keep the original disk unchanged.
The target patches may be chosen in any prescribed open neighborhood.
-/
namespace WeakSakuma
open Set Topology Tower Metric
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StandardDisk → E} {n : ℕ}

structure Carrier (f : StandardDisk → E) (n : ℕ) where
  S : Fin n → Set ℂ
  V : Fin n → Set E
  small : ∀ i, S i ⊆ closedBall 0 1
  cover : ∀ z : StandardDisk, ∃ i, z.val ∈ S i
  inside : ∀ z : StandardDisk, ∀ i, z.val ∈ S i → f z ∈ V i
  compactS : ∀ i, IsCompact (S i)
  compactV : ∀ i, IsCompact (V i)
  convexS : ∀ i, Convex ℝ (S i)
  convexV : ∀ i, Convex ℝ (V i)

namespace Carrier
variable (C : Carrier f n)

def block : Set (ℂ × E) := ⋃ i, C.S i ×ˢ C.V i

theorem compact : IsCompact C.block :=
  isCompact_iUnion fun i => (C.compactS i).prod (C.compactV i)

def graph (z : StandardDisk) : C.block :=
  ⟨(z.val,f z),by
    obtain ⟨i,hi⟩ := C.cover z
    exact mem_iUnion.mpr ⟨i,hi,C.inside z i hi⟩⟩

def base (x : C.block) : StandardDisk :=
  ⟨x.val.1,by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact C.small i hi.1⟩

theorem graph_cont (cf : Continuous f) : Continuous C.graph :=
  (continuous_subtype_val.prodMk cf).subtype_mk _

theorem base_cont : Continuous C.base := continuous_subtype_val.fst.subtype_mk _

theorem contractible (cf : Continuous f) : ContractibleSpace C.block := by
  letI : ContractibleSpace StandardDisk := disk_contractible
  let b : C(↥C.block,StandardDisk) := ⟨C.base,C.base_cont⟩
  let g : C(StandardDisk,↥C.block) := ⟨C.graph,C.graph_cont cf⟩
  have h : (ContinuousMap.id ↥C.block).Homotopic (g.comp b) := by
    let H (p : I × ↥C.block) : ℂ × E :=
      (p.2.val.1,(1-p.1.val) • p.2.val.2 + p.1.val • f (C.base p.2))
    have cH : Continuous H := by
      have t : Continuous (fun p : I × ↥C.block => p.1.val) := continuous_fst.subtype_val
      exact continuous_snd.subtype_val.fst.prodMk
        (((continuous_const.sub t).smul continuous_snd.subtype_val.snd).add
          (t.smul (cf.comp (C.base_cont.comp continuous_snd))))
    have inH (p) : H p ∈ C.block := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp p.2.property
      exact mem_iUnion.mpr ⟨i,hi.1,C.convexV i hi.2 (C.inside (C.base p.2) i hi.1)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩
    refine ⟨⟨⟨fun p => ⟨H p,inH p⟩,cH.subtype_mk _⟩,?_,?_⟩⟩
    · intro x
      apply Subtype.ext
      change H (0,x) = x.val
      simp [H]
    · intro x
      apply Subtype.ext
      change H (1,x) = (x.val.1,f (C.base x))
      simp [H]
  obtain ⟨p,hp⟩ := ((id_nullhomotopic StandardDisk).comp_right g).comp_left b
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨p,h.trans hp⟩

def stage : Stage ↥C.block where
  X := E
  f := fun x => x.val.2
  cf := continuous_subtype_val.snd

def incl (x : ℂ × E) : C.block := by
  classical
  exact if hx : x ∈ C.block then ⟨x,hx⟩ else C.graph ⟨0,by simp⟩

theorem incl_eq (x : ℂ × E) (h : x ∈ C.block) : (C.incl x).val = x := by simp [incl,h]

theorem cell_mem (i) {x} (hx : x ∈ C.S i ×ˢ C.V i) : x ∈ C.block := mem_iUnion.mpr ⟨i,hx⟩

def charts : Charts C.stage n (ℂ × E) E where
  cell i := C.S i ×ˢ C.V i
  convex i := (C.convexS i).prod (C.convexV i)
  chart _ := C.incl
  cont i := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact continuousOn_id.congr (fun x hx => C.incl_eq x (C.cell_mem i hx))
  cover x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact ⟨i,x.val,hi,Subtype.ext (C.incl_eq _ x.property)⟩
  coord := id
  inj := Function.injective_id
  affine i x hx y hy a b ha hb ab := by
    have hh := ((C.convexS i).prod (C.convexV i)) hx hy ha hb ab
    change (C.incl (a • x + b • y)).val.2 = a • (C.incl x).val.2 + b • (C.incl y).val.2
    rw [C.incl_eq _ (C.cell_mem i hh),C.incl_eq _ (C.cell_mem i hx),C.incl_eq _ (C.cell_mem i hy)]
    rfl

theorem exists_of_open [FiniteDimensional ℝ E] (cf : Continuous f) {U : Set E}
    (op : IsOpen U) (sub : range f ⊆ U) :
    ∃ n, ∃ L : Carrier f n, (∀ i, L.V i ⊆ U) ∧
      ∀ z : StandardDisk, ∃ i, z.val ∈ L.S i ∧ f z ∈ interior (L.V i) := by
  obtain ⟨r,hr,safe⟩ := (isCompact_range cf).exists_thickening_subset_open op sub
  have e : 0 < r/2 := half_pos hr
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) (r/2) e
  obtain ⟨t,_,ht,cov⟩ := finite_cover_balls_of_compact
    (show IsCompact (univ : Set StandardDisk) from isCompact_univ) (half_pos hδ)
  letI := ht.fintype
  let a (i : Fin (Fintype.card t)) : StandardDisk := ((Fintype.equivFin t).symm i).val
  let S (i) := closedBall (0 : ℂ) 1 ∩ closedBall (a i).val (δ/2)
  let V (i) := closedBall (f (a i)) (r/2)
  have cover (z : StandardDisk) : ∃ i, z.val ∈ S i := by
    obtain ⟨w,hw⟩ := mem_iUnion.mp (cov (mem_univ z))
    obtain ⟨m,hm⟩ := mem_iUnion.mp hw
    refine ⟨Fintype.equivFin t ⟨w,m⟩,z.property,?_⟩
    have same : a (Fintype.equivFin t ⟨w,m⟩) = w := by simp [a]
    rw [same]
    exact (Metric.mem_ball.mp hm).le
  have good (z : StandardDisk) (i) (hi : z.val ∈ S i) : f z ∈ ball (f (a i)) (r/2) :=
    close (lt_of_le_of_lt (show dist z (a i) ≤ δ/2 from hi.2) (half_lt_self hδ))
  let L : Carrier f (Fintype.card t) := {
    S := S, V := V, small := fun _ => inter_subset_left, cover := cover
    inside := fun z i hi => ball_subset_closedBall (good z i hi)
    compactS := fun i => (isCompact_closedBall _ _).inter_right isClosed_closedBall
    compactV := fun i => isCompact_closedBall _ _
    convexS := fun i => (convex_closedBall _ _).inter (convex_closedBall _ _)
    convexV := fun i => convex_closedBall _ _ }
  refine ⟨_,L,?_,?_⟩
  · intro i y hy
    exact safe (Metric.mem_thickening_iff.mpr ⟨_,mem_range_self (a i),
      lt_of_le_of_lt (show dist y (f (a i)) ≤ r/2 from hy) (half_lt_self hr)⟩)
  intro z
  obtain ⟨i,hi⟩ := cover z
  exact ⟨i,hi,interior_maximal ball_subset_closedBall isOpen_ball (good z i hi)⟩

end Carrier
end
end WeakSakuma

end

section
/-! ## ContinuousTower -/

/-!
# A terminal lift of the original disk

All ambient cells can be taken in any open neighborhood of the image.
The lifted disk remains the given disk after projection, point for point.
The thickened graph is used only for the ascent. Its top space still
requires a relative boundary construction for disk replacement.
-/
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StandardDisk → E} {n : ℕ}

namespace Carrier

variable (L : Carrier f n)

theorem local_section (B : Stage ↥L.block) (r : Projection L.stage B)
    (z : StandardDisk) (i : Fin n) (hz : z.val ∈ L.S i) :
    ∃ s : ↥(L.V i) → B.X, Continuous s ∧ (∀ y, r.q (s y) = y.val) ∧
      s ⟨f z,L.inside z i hz⟩ = B.f (L.graph z) := by
  let b (y : ↥(L.V i)) : L.block :=
    ⟨(z.val,y.val),L.cell_mem i ⟨hz,y.property⟩⟩
  have c : Continuous b := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  exact ⟨B.f ∘ b,B.cf.comp c,fun y => r.proj (b y),rfl⟩

/-- The ambient image lies in U, and a section of the projection
through each point of the lifted disk is defined on a neighborhood. -/
structure Last (B : Stage ↥L.block) (j : ℕ) (U : Set E) : Prop where
  chain : Chain (Move Full (fun _ p => p.Two)) (imageStage L.stage) B j
  full : Full B
  bound : j ≤ n^2
  terminal : TerminalImage B
  disk : Continuous (B.f ∘ L.graph)
  projection : ∃ r : Projection L.stage B, (∀ y, r.q y ∈ U) ∧
    (∀ z, r.q (B.f (L.graph z)) = f z) ∧
    ∀ z : StandardDisk, ∃ i, f z ∈ interior (L.V i) ∧
      ∃ s : ↥(L.V i) → B.X, Continuous s ∧ (∀ y, r.q (s y) = y.val) ∧
        ∃ x : ↥(L.V i), x.val = f z ∧ s x = B.f (L.graph z)

theorem lift (cf : Continuous f) {U : Set E}
    (sub : ∀ i, L.V i ⊆ U)
    (room : ∀ z : StandardDisk, ∃ i, z.val ∈ L.S i ∧ f z ∈ interior (L.V i)) :
    ∃ (B : Stage ↥L.block) (j : ℕ), L.Last B j U := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI : ContractibleSpace ↥L.block := L.contractible cf
  obtain ⟨B,j,t,h,b,stop⟩ := last_double_image L.charts
  obtain ⟨r⟩ := t.projects_image
  refine ⟨B,j,t,h,b,terminal_image stop,B.cf.comp (L.graph_cont cf),r,?_,
    fun z => r.proj (L.graph z),?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := h y
    rw [r.proj]
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact sub i hi.2
  intro z
  obtain ⟨i,hi,mem⟩ := room z
  obtain ⟨s,c,p,q⟩ := L.local_section B r z i hi
  exact ⟨i,mem,s,c,p,⟨f z,L.inside z i hi⟩,rfl,q⟩

end Carrier

variable [FiniteDimensional ℝ E]

theorem continuous_tower (cf : Continuous f) {U : Set E} (op : IsOpen U)
    (sub : range f ⊆ U) :
    ∃ (n : ℕ) (L : Carrier f n) (B : Stage ↥L.block) (j : ℕ), L.Last B j U := by
  obtain ⟨n,L,h,room⟩ := Carrier.exists_of_open cf op sub
  exact ⟨n,L,L.lift cf h room⟩

/-- A signed winding family gives a proper disk and a finite double
cover ascent in the complement of the core. No PL approximation or
triangulation data are needed for the ascent. -/
theorem winding_one_tower (dim : 3 ≤ Module.finrank ℝ E)
    {F : Domain → E} (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ (m : ℤ) (f : StandardDisk → E), IsClosedEmbedding (slope F m) ∧
      ProperMap F m f ∧
      ∃ (n : ℕ) (L : Carrier f n) (B : Stage ↥L.block) (j : ℕ),
        L.Last B j (core F)ᶜ ∧
        (∀ z w, 1/2 < ‖z.val‖ → B.f (L.graph z) = B.f (L.graph w) → z = w) ∧
        IsClosedEmbedding (fun s => B.f (L.graph (diskBoundary s))) := by
  obtain ⟨m,emb,f,h⟩ := (winding_one_disk dim cf hi ho).mp total
  have sub : range f ⊆ (core F)ᶜ := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective z
    by_cases ht : t = 0
    · subst t
      change f (diskBoundary s) ∈ (core F)ᶜ
      rw [h.boundary]
      exact exterior_subset F (mem_exterior (unit_inj F hi)
        (p := (s,rim (m • s))) (rim_norm _))
    have pos := t.property.1.lt_of_ne (fun e => ht (Subtype.ext e.symm))
    have clear := h.proper (diskPoint (s,t)) (by rw [diskPoint_norm]; exact sub_lt_self _ pos)
    exact fun ⟨p,hp,eq⟩ => clear ⟨p,by
      change p.2 = 0 at hp
      simp [Tube,hp],eq⟩
  obtain ⟨n,L,B,j,last⟩ := continuous_tower h.cont (compact_core cf).isClosed.isOpen_compl sub
  obtain ⟨r,_,proj,_⟩ := last.projection
  refine ⟨m,f,emb,h,n,L,B,j,last,?_,?_⟩
  · intro z w hz eq
    exact h.isolated z w hz ((proj _).symm.trans ((congrArg r.q eq).trans (proj _)))
  have c : Continuous diskBoundary :=
    diskPoint_spans.1.comp (continuous_id.prodMk continuous_const)
  apply (last.disk.comp c).isClosedEmbedding
  intro s t eq
  apply emb.injective
  rw [← h.boundary s,← h.boundary t,← proj,← proj (diskBoundary t)]
  exact congrArg r.q eq

end
end WeakSakuma

end

end

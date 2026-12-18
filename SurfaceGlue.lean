module

public import Winding

/-!
# Realizing the surface induction by embeddings

We realize a disk with both its support and boundary prescribed. Two
disks may be joined along any common embedded closed arc. We
construct parametrizations of both boundaries extending that arc. Reparametrization by coning on each disk
makes the maps match on the joining arc. Injectivity is checked on the
whole union, including the endpoints.
-/

@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function Metric
noncomputable section

variable {X : Type*} [TopologicalSpace X] {U V B D R : Set X}

/-- A disk in an ambient space, with a specified boundary set. -/
def EmbeddedFace (U B : Set X) : Prop :=
  ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ range f = U ∧ range (f ∘ diskBoundary) = B

/-- An arbitrary homeomorphic parametrization of the boundary extends. -/
theorem EmbeddedFace.prescribe (h : EmbeddedFace U B)
    {a : T → X} (ea : IsEmbedding a) (im : range a = B) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ range f = U ∧ ∀ s, f (diskBoundary s) = a s := by
  obtain ⟨f,ef,rf,bf⟩ := h
  obtain ⟨g,hg⟩ := trace_matching ea (ef.isEmbedding.comp boundary_emb) (im.trans bf.symm)
  obtain ⟨G,hG⟩ := extend_by_coning g
  refine ⟨f ∘ G,ef.comp G.isClosedEmbedding,(G.surjective.range_comp f).trans rf,?_⟩
  intro s
  rw [comp_apply,diskBoundary,hG]
  exact hg s

namespace HalfSquare

abbrev Box := ↥(closedBall (0 : ℝ × ℝ) 1)
abbrev Rim := ↥(sphere (0 : ℝ × ℝ) 1)
abbrev Side := ↥(Icc (-1 : ℝ) 1)

def edge (r : Rim) : Box := ⟨r.val,sphere_subset_closedBall r.property⟩

def radial (p : T × I) : Box :=
  ⟨(1-p.2.val) • rim p.1,by
    rw [mem_closedBall,dist_zero_right,norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),
      rim_norm,mul_one]
    exact sub_le_self _ p.2.property.1⟩

theorem radial_norm (p : T × I) : ‖(radial p).val‖ = 1-p.2.val := by
  change ‖(1-p.2.val) • rim p.1‖ = _
  rw [norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),rim_norm,mul_one]

theorem spans : IsSpanningDisk (edge ∘ square) radial := by
  refine ⟨((continuous_const.sub continuous_snd.subtype_val).smul
    (rim_cont.comp continuous_fst)).subtype_mk _,?_,?_⟩
  · intro s
    apply Subtype.ext
    simp [radial,rim,edge]
  intro p q
  constructor
  · intro eq
    have e : p.2 = q.2 := by
      apply Subtype.ext
      have h := congrArg (fun z : Box => ‖z.val‖) eq
      simp only [radial_norm] at h
      linarith
    by_cases h : q.2 = 1
    · exact Or.inr ⟨e.trans h,h⟩
    have nz : 1 - q.2.val ≠ 0 := sub_ne_zero.mpr (fun h' => h (Subtype.ext h'.symm))
    have ee := congrArg Subtype.val eq
    change (1-p.2.val) • rim p.1 = (1-q.2.val) • rim q.1 at ee
    rw [e] at ee
    exact Or.inl (Prod.ext (rim_inj (smul_right_injective (ℝ × ℝ) nz ee)) e)
  rintro (rfl|⟨a,b⟩)
  · rfl
  apply Subtype.ext
  simp [radial,a,b]

theorem radial_surjective : Surjective radial := by
  intro x
  by_cases e : x.val = 0
  · exact ⟨(0,1),Subtype.ext (by simp [radial,e])⟩
  have h := norm_pos_iff.mpr e
  have le : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
  let t : I := ⟨1-‖x.val‖,sub_nonneg.mpr le,sub_le_self _ h.le⟩
  refine ⟨(angle x.val h,t),Subtype.ext ?_⟩
  change (1-(1-‖x.val‖)) • rim (angle x.val h) = x.val
  rw [rim_angle,sub_sub_cancel,smul_inv_smul₀ h.ne']

theorem square_disk :
    ∃ e : StandardDisk ≃ₜ Box, ∀ s, e (diskBoundary s) = edge (square s) := by
  obtain ⟨f,ef,bf,rf⟩ := spans.standard_disk
  have surj : Surjective f := range_eq_univ.mp (rf.trans radial_surjective.range_eq)
  let e := Equiv.ofBijective f ⟨ef.injective,surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ef.continuous,bf⟩

theorem bounds {p : ℝ × ℝ} :
    p ∈ closedBall (0 : ℝ × ℝ) 1 ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]

theorem norm_side (p : Box) :
    ‖p.val‖ = 1 ↔ |p.val.1| = 1 ∨ |p.val.2| = 1 := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |p.val.1| |p.val.2| with h|h
  · rw [max_eq_right h]
    exact ⟨.inr,fun d => d.elim (fun e => le_antisymm b (e.symm.le.trans h)) id⟩
  rw [max_eq_left h]
  exact ⟨.inl,fun d => d.elim id (fun e => le_antisymm a (e.symm.le.trans h))⟩

def bottom (x : Side) : Rim :=
  ⟨(x.val,-1),by
    rw [mem_sphere,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_neg,abs_one,max_eq_right (abs_le.mpr x.property)]⟩

def outer : Set Rim := {r | |r.val.1| = 1 ∨ r.val.2 = 1}

def sign (b : Bool) : ℝ := if b then 1 else -1

def half (b : Bool) (p : Box) : Box :=
  ⟨(p.val.1,sign b * ((1+p.val.2)/2)),by
    apply bounds.mpr
    obtain ⟨x,y⟩ := bounds.mp p.property
    refine ⟨x,?_⟩
    dsimp only
    obtain ⟨l,u⟩ := abs_le.mp y
    cases b <;> simp [sign,abs_le] <;> constructor <;> linarith⟩

theorem half_cont (b : Bool) : Continuous (half b) :=
  (continuous_subtype_val.fst.prodMk (continuous_const.mul
    ((continuous_const.add continuous_subtype_val.snd).div_const (2:ℝ)))).subtype_mk _

theorem half_inj (b : Bool) : Injective (half b) := by
  intro p q eq
  apply Subtype.ext
  apply Prod.ext
  · have a := congrArg (fun z : Box => z.val.1) eq
    exact a
  have e := congrArg (fun z : Box => z.val.2) eq
  cases b <;> simp [half,sign] at e <;> linarith

theorem half_bottom (x : Side) :
    half true (edge (bottom x)) = half false (edge (bottom x)) := by
  apply Subtype.ext
  simp [half,edge,bottom]

theorem half_meet {p q : Box} (eq : half true p = half false q) :
    ∃ x, p = edge (bottom x) ∧ q = edge (bottom x) := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  have c := (abs_le.mp b).1
  have d := (abs_le.mp (bounds.mp q.property).2).1
  have e := congrArg (fun z : Box => z.val.2) eq
  simp [half,sign] at e
  let x : Side := ⟨p.val.1,abs_le.mp a⟩
  have hp : p = edge (bottom x) := Subtype.ext (Prod.ext rfl (show p.val.2 = -1 by linarith))
  exact ⟨x,hp,half_inj false (eq.symm.trans ((congrArg (half true) hp).trans (half_bottom _)))⟩

theorem half_cover (p : Box) : ∃ b q, half b q = p := by
  obtain ⟨x,y⟩ := bounds.mp p.property
  obtain ⟨l,u⟩ := abs_le.mp y
  rcases le_total 0 p.val.2 with h|h
  · refine ⟨true,⟨(p.val.1,2*p.val.2-1),bounds.mpr ⟨x,abs_le.mpr ⟨?_,?_⟩⟩⟩,?_⟩
    · dsimp; linarith
    · dsimp; linarith
    apply Subtype.ext
    apply Prod.ext
    · rfl
    simp [half,sign]
  refine ⟨false,⟨(p.val.1,-2*p.val.2-1),bounds.mpr ⟨x,abs_le.mpr ⟨?_,?_⟩⟩⟩,?_⟩
  · dsimp; linarith
  · dsimp; linarith
  apply Subtype.ext
  apply Prod.ext
  · rfl
  simp [half,sign]; ring

theorem on_outer (b : Bool) (p : Box) :
    ‖(half b p).val‖ = 1 ↔ ∃ r ∈ outer, edge r = p := by
  obtain ⟨_,a⟩ := bounds.mp p.property
  have pos : 0 ≤ (1+p.val.2)/2 := by linarith [(abs_le.mp a).1]
  have e : |(half b p).val.2| = (1+p.val.2)/2 := by
    cases b <;> simp [half,sign,abs_of_nonneg pos]
  rw [norm_side,e]
  have h : (1+p.val.2)/2 = 1 ↔ p.val.2 = 1 := by constructor <;> intro <;> linarith
  rw [h]
  change (|p.val.1| = 1 ∨ p.val.2 = 1) ↔ _
  constructor
  · intro z
    have h' : p.val ∈ sphere (0 : ℝ × ℝ) 1 := by
      rw [mem_sphere,dist_zero_right,norm_side]
      exact z.imp_right fun v => by rw [v,abs_one]
    exact ⟨⟨p.val,h'⟩,z,rfl⟩
  rintro ⟨r,h',rfl⟩
  exact h'

/-- The two copies of a square are identified over their bottom sides only. -/
theorem paste [T2Space X] (u v : Box → X) (cu : Continuous u) (cv : Continuous v)
    (iu : Injective u) (iv : Injective v)
    (seam : ∀ x, u (edge (bottom x)) = v (edge (bottom x)))
    (cross : ∀ p q, u p = v q → ∃ x, p = edge (bottom x) ∧ q = edge (bottom x)) :
    ∃ f : Box → X, IsClosedEmbedding f ∧
      (∀ p, f (half true p) = u p) ∧ (∀ p, f (half false p) = v p) := by
  let P : C(Box ⊕ Box, Box) := ⟨Sum.elim (half true) (half false),
    continuous_sum_dom.mpr ⟨half_cont true,half_cont false⟩⟩
  let K : C(Box ⊕ Box, X) := ⟨Sum.elim u v,continuous_sum_dom.mpr ⟨cu,cv⟩⟩
  have surj : Surjective P := by
    intro x
    obtain ⟨b,q,rfl⟩ := half_cover x
    cases b
    · exact ⟨.inr q,rfl⟩
    exact ⟨.inl q,rfl⟩
  have quot : IsQuotientMap P :=
    P.continuous.isClosedMap.isQuotientMap P.continuous surj
  have both (p q) : half true p = half false q ↔ u p = v q := by
    constructor
    · intro e
      obtain ⟨x,rfl,rfl⟩ := half_meet e
      exact seam x
    intro e
    obtain ⟨x,rfl,rfl⟩ := cross p q e
    exact half_bottom x
  have iff (p q) : P p = P q ↔ K p = K q := by
    cases p <;> cases q
    · exact (half_inj true).eq_iff.trans iu.eq_iff.symm
    · exact both _ _
    · exact eq_comm.trans ((both _ _).trans eq_comm)
    exact (half_inj false).eq_iff.trans iv.eq_iff.symm
  have fact : FactorsThrough K P := fun _ _ e => (iff _ _).mp e
  let f := quot.lift K fact
  have eq (p) : f (P p) = K p := DFunLike.congr_fun (quot.lift_comp K fact) p
  refine ⟨f,f.continuous.isClosedEmbedding ?_,fun p => eq (.inl p),fun p => eq (.inr p)⟩
  intro x y e
  obtain ⟨a,rfl⟩ := surj x
  obtain ⟨b,rfl⟩ := surj y
  exact (iff a b).mpr ((eq a).symm.trans (e.trans (eq b)))

end HalfSquare
open HalfSquare

/-- Boundary data for two pieces that share a closed arc. Each chart
places its arc on the bottom side of a square. The hypotheses specify
only the boundaries and their overlap, with no disk parametrizations. -/
structure GlueData (U B V D R : Set X) where
  a : Rim → X
  b : Rim → X
  ea : IsEmbedding a
  eb : IsEmbedding b
  ia : range a = B
  ib : range b = D
  seam : ∀ x, a (bottom x) = b (bottom x)
  meet : U ∩ V = range (a ∘ bottom)
  result : R = a '' outer ∪ b '' outer

theorem EmbeddedFace.on_square (h : EmbeddedFace U B)
    (a : Rim → X) (ea : IsEmbedding a) (ia : range a = B) :
    ∃ f : Box → X, IsClosedEmbedding f ∧ range f = U ∧ ∀ r, f (edge r) = a r := by
  obtain ⟨g,eg,rg,bg⟩ := h.prescribe (ea.comp square.isEmbedding)
    ((square.surjective.range_comp a).trans ia)
  obtain ⟨e,bd⟩ := square_disk
  refine ⟨g ∘ e.symm,eg.comp e.symm.isClosedEmbedding,(e.symm.surjective.range_comp g).trans rg,?_⟩
  intro r
  obtain ⟨s,rfl⟩ := square.surjective r
  rw [comp_apply,← bd,e.symm_apply_apply,bg]
  rfl

theorem EmbeddedFace.of_square {f : Box → X} (hf : IsClosedEmbedding f)
    (im : range f = U) (edgeImage : f '' {p : Box | ‖p.val‖ = 1} = B) :
    EmbeddedFace U B := by
  obtain ⟨e,bd⟩ := square_disk
  refine ⟨f ∘ e,hf.comp e.isClosedEmbedding,(e.surjective.range_comp f).trans im,?_⟩
  rw [← edgeImage,comp_assoc,range_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    rw [comp_apply,bd]
    exact (show ‖(square s).val‖ = 1 by
      simpa only [mem_sphere,dist_zero_right] using (square s).property)
  intro hp
  let r : Rim := ⟨p.val,by rw [mem_sphere,dist_zero_right]; exact hp⟩
  exact ⟨square.symm r,by rw [comp_apply,bd,square.apply_symm_apply]; rfl⟩

/-- Gluing along an entire common arc yields an embedded disk with
exactly the specified new outer boundary. -/
theorem EmbeddedFace.glue [T2Space X] (h : EmbeddedFace U B)
    (k : EmbeddedFace V D) (d : GlueData U B V D R) : EmbeddedFace (U ∪ V) R := by
  obtain ⟨u,eu,ru,bu⟩ := h.on_square d.a d.ea d.ia
  obtain ⟨v,ev,rv,bv⟩ := k.on_square d.b d.eb d.ib
  have seam (x) : u (edge (bottom x)) = v (edge (bottom x)) :=
    (bu _).trans ((d.seam x).trans (bv _).symm)
  have cross (p q) (eq : u p = v q) : ∃ x, p = edge (bottom x) ∧ q = edge (bottom x) := by
    have mem : u p ∈ U ∩ V := ⟨ru ▸ mem_range_self p,by rw [eq,← rv]; exact mem_range_self q⟩
    rw [d.meet] at mem
    obtain ⟨x,ex⟩ := mem
    have hx : u (edge (bottom x)) = u p := (bu _).trans ex
    exact ⟨x,eu.injective hx.symm,ev.injective (eq.symm.trans (hx.symm.trans (seam _)))⟩
  obtain ⟨f,ef,lo,hi⟩ := paste u v eu.continuous ev.continuous eu.injective ev.injective seam cross
  apply EmbeddedFace.of_square ef
  · rw [← ru,← rv]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨b,q,rfl⟩ := half_cover p
      cases b
      · exact .inr ⟨q,(hi q).symm⟩
      exact .inl ⟨q,(lo q).symm⟩
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,lo p⟩
    exact ⟨_,hi p⟩
  rw [d.result]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,q,rfl⟩ := half_cover p
    obtain ⟨r,hr,rfl⟩ := (on_outer b q).mp hp
    cases b
    · exact .inr ⟨r,hr,((hi _).trans (bv _)).symm⟩
    exact .inl ⟨r,hr,((lo _).trans (bu _)).symm⟩
  rintro (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
  · exact ⟨_,(on_outer true _).mpr ⟨r,hr,rfl⟩,(lo _).trans (bu _)⟩
  exact ⟨_,(on_outer false _).mpr ⟨r,hr,rfl⟩,(hi _).trans (bv _)⟩


/-- The closed standard 2-simplex in the plane. -/
abbrev Simplex := ↥{w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}

def sides : Set Simplex := {w | w.val.1 = 0 ∨ w.val.2 = 0 ∨ w.val.1+w.val.2 = 1}

/-- Parametrizing the base case uses an embedding of an ordinary
triangle and identifies its three sides. -/
def Triangle (U B : Set X) : Prop :=
  ∃ t : Simplex → X, IsEmbedding t ∧ range t = U ∧ t '' sides = B

namespace HalfSquare

/-- The two affine pieces along the rising diagonal map the fourth
corner to the midpoint of the hypotenuse. -/
def triCoord (p : ℝ × ℝ) :=
  ((2*p.1 + 1 - min p.1 p.2)/4, (2*p.2 + 1 - min p.1 p.2)/4)

def boxCoord (w : ℝ × ℝ) :=
  (2*(w.1 + min w.1 w.2)-1,2*(w.2 + min w.1 w.2)-1)

def tri (p : Box) : Simplex :=
  ⟨triCoord p.val,by
    obtain ⟨a,b⟩ := bounds.mp p.property
    obtain ⟨l,u⟩ := abs_le.mp a
    obtain ⟨k,v⟩ := abs_le.mp b
    dsimp [triCoord]
    rcases le_total p.val.1 p.val.2 with h|h
    · rw [min_eq_left h]; exact ⟨by linarith,by linarith,by linarith⟩
    rw [min_eq_right h]; exact ⟨by linarith,by linarith,by linarith⟩⟩

def box (w : Simplex) : Box :=
  ⟨boxCoord w.val,by
    obtain ⟨a,b,c⟩ := w.property
    apply bounds.mpr
    dsimp [boxCoord]
    rw [abs_le,abs_le]
    rcases le_total w.val.1 w.val.2 with h|h
    · rw [min_eq_left h]
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    rw [min_eq_right h]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩⟩

theorem tri_left : LeftInverse box tri := by
  intro p
  apply Subtype.ext
  simp only [box,tri,boxCoord,triCoord]
  rcases le_total p.val.1 p.val.2 with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    apply Prod.ext <;> dsimp <;> linarith
  rw [min_eq_right h,min_eq_right (by linarith)]
  apply Prod.ext <;> dsimp <;> linarith

theorem tri_right : RightInverse box tri := by
  intro w
  apply Subtype.ext
  simp only [box,tri,boxCoord,triCoord]
  rcases le_total w.val.1 w.val.2 with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    apply Prod.ext <;> dsimp <;> linarith
  rw [min_eq_right h,min_eq_right (by linarith)]
  apply Prod.ext <;> dsimp <;> linarith

theorem tri_cont : Continuous tri := by
  unfold tri triCoord
  fun_prop

theorem tri_edge (p : Box) : tri p ∈ sides ↔ ‖p.val‖ = 1 := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  obtain ⟨l,u⟩ := abs_le.mp a
  obtain ⟨k,v⟩ := abs_le.mp b
  rw [norm_side,abs_eq (by norm_num : 0 ≤ (1:ℝ)),abs_eq (by norm_num : 0 ≤ (1:ℝ))]
  dsimp [tri,sides,triCoord]
  rcases le_total p.val.1 p.val.2 with h|h
  · rw [min_eq_left h]
    constructor
    · rintro (e|e|e)
      · left; right; linarith
      · right; right; linarith
      right; left; linarith
    rintro ((e|e)|(e|e))
    · right; right; linarith
    · left; linarith
    · right; right; linarith
    left; linarith
  rw [min_eq_right h]
  constructor
  · rintro (e|e|e)
    · left; right; linarith
    · right; right; linarith
    left; left; linarith
  rintro ((e|e)|(e|e))
  · right; right; linarith
  · right; left; linarith
  · right; right; linarith
  right; left; linarith

end HalfSquare

theorem Triangle.embedded [T2Space X] (t : Triangle U B) : EmbeddedFace U B := by
  obtain ⟨f,ef,im,br⟩ := t
  have e := (ef.continuous.comp tri_cont).isClosedEmbedding (ef.injective.comp tri_left.injective)
  apply EmbeddedFace.of_square e ((tri_right.surjective.range_comp f).trans im)
  rw [← br,image_comp]
  congr 1
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (tri_edge p).mpr hp
  intro h
  obtain ⟨p,rfl⟩ := tri_right.surjective w
  exact ⟨p,(tri_edge p).mp h,rfl⟩

namespace Rules

variable {P : Type} {R₀ : Rules P} {support boundary : P → Set X}

/-- The geometric interpretation of local cuts. A cut supplies two
pieces in the same space with the specified overlap. A peel supplies
a single triangle attached to the remaining piece. -/
structure Realization (R₀ : Rules P) (support boundary : P → Set X) : Prop where
  one : ∀ p, (R₀.sk p).f = 1 → Triangle (support p) (boundary p)
  chord : ∀ p a C, (R₀.sk p).Chord a → R₀.split p a C → C.n = 2 →
    ∃ i j : Fin C.n, i ≠ j ∧ support p = support (C.pieces i) ∪ support (C.pieces j) ∧
      Nonempty (GlueData (support (C.pieces i)) (boundary (C.pieces i))
        (support (C.pieces j)) (boundary (C.pieces j)) (boundary p))
  peel : ∀ p a t q, (R₀.sk p).d₁ (atom a) = atom t → (R₀.sk p).FreeCorner t →
    R₀.peel p a t q → ∃ U B, Triangle U B ∧ support p = support q ∪ U ∧
      Nonempty (GlueData (support q) (boundary q) U B (boundary p))

variable [T2Space X]

theorem Realization.gluing (G : R₀.Realization support boundary) :
    R₀.Gluing (fun p => EmbeddedFace (support p) (boundary p)) := by
  constructor
  · exact fun p h => (G.one p h).embedded
  · intro p a C c s n ih
    obtain ⟨i,j,_,e,⟨d⟩⟩ := G.chord p a C c s n
    rw [e]
    exact (ih i).glue (ih j) d
  intro p a t q edge corner peel h
  obtain ⟨U,B,k,e,⟨d⟩⟩ := G.peel p a t q edge corner peel
  rw [e]
  exact h.glue k.embedded d

/-- The resulting embedding extends any prescribed parametrization of
the boundary curve. -/
theorem Realization.parametrized (G : R₀.Realization support boundary)
    (p : P) (one : (R₀.sk p).chi = 1)
    {a : T → X} (ea : IsEmbedding a) (im : range a = boundary p) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ range f = support p ∧
      ∀ s, f (diskBoundary s) = a s :=
  (R₀.disk G.gluing p one).prescribe ea im

theorem Realization.cut (G : R₀.Realization support boundary) {S : Skeleton}
    (C : S.Cut) (p : Fin C.n → P) (models : ∀ i, R₀.sk (p i) = C.pieces i)
    (two : S.chi = 2) :
    C.n = 2 ∧ ∀ i, EmbeddedFace (support (p i)) (boundary (p i)) :=
  R₀.cut_disks G.gluing C p models two

end Rules

namespace HalfSquare

/-- A real lift which traverses exactly one period in increasing order
induces a homeomorphism of the circle. -/
theorem one_turn {F : ℝ → ℝ} (cf : Continuous F) (mono : StrictMonoOn F (Icc 0 1))
    (ends : F 1 = F 0 + 1) :
    ∃ g : T ≃ₜ T, ∀ x ∈ Ico (0 : ℝ) 1, g (modOne x) = modOne (F x) := by
  let h := AddCircle.liftIco (1 : ℝ) 0 (modOne ∘ F)
  have ch : Continuous h := by
    apply AddCircle.liftIco_zero_continuous _ (modOne_cont.comp cf).continuousOn
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    simp [ends,modOne_add,one]
  have eh (x) (hx : x ∈ Ico (0 : ℝ) 1) : h (modOne x) = modOne (F x) :=
    AddCircle.liftIco_zero_coe_apply (f := modOne ∘ F) hx
  have bounded {x} (hx : x ∈ Ico (0 : ℝ) 1) : F x ∈ Ico (F 0) (F 0 + 1) := by
    have mx : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.le⟩
    rw [← ends]
    exact ⟨mono.monotoneOn ⟨le_rfl,zero_le_one⟩ mx hx.1,mono mx ⟨zero_le_one,le_rfl⟩ hx.2⟩
  have inj : Injective h := by
    intro s t e
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico s
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico t
    have eq : modOne (F x) = modOne (F y) := (eh x hx).symm.trans (e.trans (eh y hy))
    have E := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounded hx) (bounded hy)).mp eq
    rw [mono.injOn ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ E]
  have surj : Surjective h := by
    intro s
    obtain ⟨x,⟨l,u⟩,eq⟩ := AddCircle.eq_coe_Ico (s - modOne (F 0))
    have m : F 0 + x ∈ Icc (F 0) (F 1) := ⟨by linarith,by linarith⟩
    obtain ⟨t,⟨ht,lt⟩,et⟩ := intermediate_value_Icc zero_le_one cf.continuousOn m
    refine ⟨modOne t,?_⟩
    have hlt : t < 1 := lt_of_le_of_ne lt (by intro e; rw [e] at et; linarith)
    rw [eh t ⟨ht,hlt⟩,et,modOne_add]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp eq.symm).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨inj,surj⟩) ch,eh⟩

def quarter (x : ℝ) : I :=
  ⟨min (4*x) 1 ⊔ 0,le_sup_right,sup_le (min_le_right _ _) zero_le_one⟩

theorem quarter_cont : Continuous quarter :=
  (((continuous_const.mul continuous_id').min continuous_const).max continuous_const).subtype_mk _

theorem quarter_val (t : I) : quarter (t.val/4) = t := by
  apply Subtype.ext
  change max (min (4*(t.val/4)) 1) 0 = t.val
  rw [show 4*(t.val/4) = t.val by ring,min_eq_left t.property.2,max_eq_left t.property.1]

theorem increasing_arc {a : I → ℝ} (ca : Continuous a) (ma : StrictMono a)
    (inj : Injective (modOne ∘ a)) :
    ∃ g : T ≃ₜ T, ∀ t : I, g (modOne (t.val/4)) = modOne (a t) := by
  have gap : a 1 < a 0 + 1 := by
    by_contra! big
    obtain ⟨t,e⟩ := intermediate_value_univ 0 1 ca (show a 0 + 1 ∈ Icc (a 0) (a 1) from
      ⟨by linarith,big⟩)
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    have ht : t = 0 := inj (by simp [e,modOne_add,one])
    rw [ht] at e
    linarith
  let c := (a 0 + 1 - a 1)/3
  have pos : 0 < c := by unfold c; linarith
  let F := fun x : ℝ => a (quarter x) + max (4*x-1) 0 * c
  have cf : Continuous F := (ca.comp quarter_cont).add (by fun_prop)
  have left (t : I) : F (t.val/4) = a t := by
    unfold F
    rw [quarter_val,max_eq_right (by linarith [t.property.2]),zero_mul,add_zero]
  have ends : F 1 = F 0 + 1 := by
    have e : F 0 = a 0 := by simpa using left 0
    have q : quarter 1 = 1 := by apply Subtype.ext; norm_num [quarter]
    rw [e]
    unfold F c
    rw [q,max_eq_left (by norm_num)]
    ring
  have mono : StrictMonoOn F (Icc 0 1) := by
    intro x hx y hy lt
    have xl := hx.1
    have xq : (quarter x).val = min (4*x) 1 :=
      max_eq_left (le_min (by linarith) zero_le_one)
    have yq : (quarter y).val = min (4*y) 1 :=
      max_eq_left (le_min (by linarith) zero_le_one)
    unfold F
    by_cases l : 4*x < 1
    · apply add_lt_add_of_lt_of_le
      · apply ma
        change (quarter x).val < (quarter y).val
        rw [xq,yq,min_eq_left l.le]
        exact lt_min (by linarith) l
      exact mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl) pos.le
    apply add_lt_add_of_le_of_lt
    · apply ma.monotone
      change (quarter x).val ≤ (quarter y).val
      rw [xq,yq]
      exact min_le_min (by linarith) le_rfl
    apply mul_lt_mul_of_pos_right _ pos
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    linarith
  obtain ⟨g,hg⟩ := one_turn cf mono ends
  refine ⟨g,fun t => ?_⟩
  rw [hg _ ⟨by linarith [t.property.1],by linarith [t.property.2]⟩,left]

theorem arc_extension {u : I → T} (cu : Continuous u) (iu : Injective u) :
    ∃ g : T ≃ₜ T, ∀ t : I, g (modOne (t.val/4)) = u t := by
  obtain ⟨a,ca,ha⟩ := circle_path_lift u cu
  change ∀ t, modOne (a t) = u t at ha
  have inj : Injective (modOne ∘ a) := (show modOne ∘ a = u from funext ha).symm ▸ iu
  rcases ca.strictMono_of_inj (fun _ _ h => inj (congrArg modOne h)) with m|m
  · obtain ⟨g,e⟩ := increasing_arc ca m inj
    exact ⟨g,fun t => (e t).trans (ha t)⟩
  have neg (x : ℝ) : modOne (-x) = -modOne x := AddCircle.coe_neg _
  have mi : StrictMono (fun t => -a t) := fun _ _ e => neg_lt_neg (m e)
  have ni : Injective (modOne ∘ (fun t => -a t)) := by
    intro s t e
    apply inj
    simpa only [comp_apply,neg,neg_inj] using e
  obtain ⟨g,e⟩ := increasing_arc ca.neg mi ni
  refine ⟨g.trans (Homeomorph.neg T),fun t => ?_⟩
  change -g (modOne (t.val/4)) = u t
  rw [e]
  change -modOne (-a t) = u t
  rw [neg,neg_neg,ha]

def side (t : I) : Side :=
  ⟨2*t.val-1,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem side_cont : Continuous side :=
  ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _

theorem side_bij : Bijective side := by
  constructor
  · intro x y e
    apply Subtype.ext
    have eq : 2*x.val-1 = 2*y.val-1 := congrArg Subtype.val e
    linarith
  intro x
  refine ⟨⟨(x.val+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩,Subtype.ext ?_⟩
  dsimp [side]
  ring

def start : T ≃ₜ Rim := (Homeomorph.addLeft (modOne (1/2))).trans square

theorem start_side (t : I) : start (modOne (t.val/4)) = bottom (side t) := by
  apply Subtype.ext
  have l := t.property.1
  have u := t.property.2
  change (square (modOne (1/2) + modOne (t.val/4))).val = (2*t.val-1,-1)
  rw [← modOne_add]
  unfold modOne
  rw [square_apply ⟨by linarith,by linarith⟩]
  unfold squareParam
  split_ifs <;> apply Prod.ext <;> dsimp <;> linarith

/-- Prescribe a closed subarc of a simple curve as the bottom side of
a square. The rest of the curve is parametrized by the other three sides. -/
theorem arc_chart {a : T → X} (ea : IsEmbedding a)
    {u : Side → X} (eu : IsEmbedding u) (sub : range u ⊆ range a) :
    ∃ b : Rim → X, IsEmbedding b ∧ range b = range a ∧ b ∘ bottom = u := by
  let v : I → range a := fun t => ⟨u (side t),sub (mem_range_self _)⟩
  let k := ea.toHomeomorph
  have cv : Continuous v := (eu.continuous.comp side_cont).subtype_mk _
  have iv : Injective v := fun _ _ e =>
    side_bij.1 (eu.injective (congrArg Subtype.val e))
  obtain ⟨g,hg⟩ := arc_extension (k.symm.continuous.comp cv) (k.symm.injective.comp iv)
  let e := start.symm.trans g
  refine ⟨a ∘ e,ea.comp e.isEmbedding,e.surjective.range_comp a,?_⟩
  funext x
  obtain ⟨t,rfl⟩ := side_bij.2 x
  change a (g (start.symm (bottom (side t)))) = u (side t)
  rw [← start_side,start.symm_apply_apply,hg]
  exact congrArg Subtype.val (k.apply_symm_apply (v t))

def inside : Set Side := {x | |x.val| < 1}

theorem outer_eq : outer = univ \ bottom '' inside := by
  ext r
  simp only [mem_diff,mem_univ,true_and]
  constructor
  · rintro h ⟨x,hx,rfl⟩
    change |x.val| = 1 ∨ (-1:ℝ) = 1 at h
    exact h.elim (ne_of_lt hx) (by norm_num)
  intro h
  by_contra bad
  change ¬ (|r.val.1| = 1 ∨ r.val.2 = 1) at bad
  obtain ⟨a,b⟩ := not_or.mp bad
  have sideR : |r.val.1| = 1 ∨ |r.val.2| = 1 := by
    apply (norm_side (edge r)).mp
    change ‖r.val‖ = 1
    simpa only [mem_sphere,dist_zero_right] using r.property
  have y := ((abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp (sideR.resolve_left a)).resolve_left b
  have x : |r.val.1| ≤ 1 := (bounds.mp (edge r).property).1
  exact h ⟨⟨r.val.1,abs_le.mp x⟩,lt_of_le_of_ne x a,Subtype.ext (Prod.ext rfl y.symm)⟩

theorem outer_image {a : Rim → X} (ea : IsEmbedding a) :
    a '' outer = range a \ (a ∘ bottom) '' inside := by
  rw [outer_eq,image_diff ea.injective,image_univ,image_image]
  rfl

end HalfSquare

/-- Intrinsic data for a gluing. The part to remove from the union
of boundaries is the open arc, so both endpoints are retained. -/
structure ArcData (U B V D R : Set X) where
  arc : Side → X
  emb : IsEmbedding arc
  meet : U ∩ V = range arc
  shared : range arc ⊆ B ∩ D
  result : R = (B ∪ D) \ arc '' inside

theorem ArcData.charts (d : ArcData U B V D R)
    (h : EmbeddedFace U B) (k : EmbeddedFace V D) : Nonempty (GlueData U B V D R) := by
  obtain ⟨f,ef,_,bf⟩ := h
  obtain ⟨g,eg,_,bg⟩ := k
  obtain ⟨a,ea,ia,sa⟩ := arc_chart (ef.isEmbedding.comp boundary_emb) d.emb
    (by rw [bf]; exact fun _ h => (d.shared h).1)
  obtain ⟨b,eb,ib,sb⟩ := arc_chart (eg.isEmbedding.comp boundary_emb) d.emb
    (by rw [bg]; exact fun _ h => (d.shared h).2)
  refine ⟨⟨a,b,ea,eb,ia.trans bf,ib.trans bg,congrFun (sa.trans sb.symm),?_,?_⟩⟩
  · rw [sa,d.meet]
  rw [outer_image ea,outer_image eb,sa,sb,ia,ib,bf,bg]
  exact d.result.trans union_diff_distrib

theorem EmbeddedFace.glue_arc [T2Space X] (h : EmbeddedFace U B)
    (k : EmbeddedFace V D) (d : ArcData U B V D R) : EmbeddedFace (U ∪ V) R := by
  obtain ⟨charts⟩ := d.charts h k
  exact h.glue k charts

namespace Rules

variable {P : Type} {R₀ : Rules P} {support boundary : P → Set X}

/-- The local gluing conditions only involve a triangle at a leaf,
the embedded common arc, and equalities of sets. No parametrizations
of the complementary boundary arcs are needed. -/
structure ArcRealization (R₀ : Rules P) (support boundary : P → Set X) : Prop where
  one : ∀ p, (R₀.sk p).f = 1 → Triangle (support p) (boundary p)
  chord : ∀ p a C, (R₀.sk p).Chord a → R₀.split p a C → C.n = 2 →
    ∃ i j : Fin C.n, i ≠ j ∧ support p = support (C.pieces i) ∪ support (C.pieces j) ∧
      Nonempty (ArcData (support (C.pieces i)) (boundary (C.pieces i))
        (support (C.pieces j)) (boundary (C.pieces j)) (boundary p))
  peel : ∀ p a t q, (R₀.sk p).d₁ (atom a) = atom t → (R₀.sk p).FreeCorner t →
    R₀.peel p a t q → ∃ U B, Triangle U B ∧ support p = support q ∪ U ∧
      Nonempty (ArcData (support q) (boundary q) U B (boundary p))

variable [T2Space X]

theorem ArcRealization.gluing (G : R₀.ArcRealization support boundary) :
    R₀.Gluing (fun p => EmbeddedFace (support p) (boundary p)) := by
  constructor
  · exact fun p h => (G.one p h).embedded
  · intro p a C c s n ih
    obtain ⟨i,j,_,e,⟨d⟩⟩ := G.chord p a C c s n
    rw [e]
    exact (ih i).glue_arc (ih j) d
  intro p a t q edge corner peel h
  obtain ⟨U,B,k,e,⟨d⟩⟩ := G.peel p a t q edge corner peel
  rw [e]
  exact h.glue_arc k.embedded d

/-- The resulting embedding extends any prescribed parametrization of
the boundary curve. -/
theorem ArcRealization.parametrized (G : R₀.ArcRealization support boundary)
    (p : P) (one : (R₀.sk p).chi = 1)
    {a : T → X} (ea : IsEmbedding a) (im : range a = boundary p) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ range f = support p ∧
      ∀ s, f (diskBoundary s) = a s :=
  (R₀.disk G.gluing p one).prescribe ea im

theorem ArcRealization.cut (G : R₀.ArcRealization support boundary) {S : Skeleton}
    (C : S.Cut) (p : Fin C.n → P) (models : ∀ i, R₀.sk (p i) = C.pieces i)
    (two : S.chi = 2) :
    C.n = 2 ∧ ∀ i, EmbeddedFace (support (p i)) (boundary (p i)) :=
  R₀.cut_disks G.gluing C p models two

end Rules


/-! ## Realizations from simplex labels

The label of a point records the vertices of the unique open simplex
containing it. A piece is specified by a collection of labels. Apart
from a chart on each triangle, all the compatibility conditions below
are equalities or inclusions of collections of labels.
-/
namespace Simplicial
variable {Vtx : Type*} {a b c : Vtx} {mark : X → Set Vtx}

/-- The three vertices, three edges, and the face. -/
def face (a b c : Vtx) : Set (Set Vtx) :=
  {s | s.Nonempty ∧ s ⊆ {a,b,c}}

/-- The two vertices and the open edge. -/
def line (b c : Vtx) : Set (Set Vtx) :=
  {s | s.Nonempty ∧ s ⊆ {b,c}}

def rimCells (a b c : Vtx) := line a b ∪ line a c ∪ line b c

/-- A true value selects the two legs, a false value the hypotenuse.
Both choices have endpoints at b and c. -/
def seamCells (legs : Bool) (a b c : Vtx) :=
  if legs then line a b ∪ line a c else line b c

def ends (b c : Vtx) : Set (Set Vtx) := {{b},{c}}

theorem rim_sub : rimCells a b c ⊆ face a b c := by
  rintro s ((⟨h,k⟩|⟨h,k⟩)|⟨h,k⟩) <;> refine ⟨h,k.trans ?_⟩ <;>
    simp [insert_subset_iff]

theorem seam_sub (legs : Bool) : seamCells legs a b c ⊆ rimCells a b c := by
  cases legs
  · exact subset_union_right
  exact subset_union_left

/-- A closed triangle with its barycentric labels. No parametrizations
of shared subarcs or of whole surfaces occur in this definition. -/
structure Chart (mark : X → Set Vtx) (a b c : Vtx) where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  f : Simplex → X
  emb : IsEmbedding f
  image : range f = mark ⁻¹' face a b c
  labels : ∀ w i, i ∈ mark (f w) ↔
    (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨
    (i = b ∧ w.val.1 ≠ 0) ∨ (i = c ∧ w.val.2 ≠ 0)

namespace Chart
variable (t : Chart mark a b c)

theorem mem (w : Simplex) : mark (t.f w) ∈ face a b c :=
  show t.f w ∈ mark ⁻¹' face a b c by rw [← t.image]; exact mem_range_self _

theorem step (w : Simplex) :
    (mark (t.f w) ∈ line a b ↔ w.val.2 = 0) ∧
    (mark (t.f w) ∈ line a c ↔ w.val.1 = 0) ∧
    (mark (t.f w) ∈ line b c ↔ w.val.1 + w.val.2 = 1) := by
  have z := (t.mem w).1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w c).mpr (.inr (.inr ⟨rfl,ne⟩)))
    simp [t.ac.symm,t.bc.symm] at bad
  · intro h
    refine ⟨z,fun i hi => ?_⟩
    rw [t.labels] at hi
    simp only [h,ne_eq,not_true_eq_false,and_false,or_false] at hi
    exact hi.imp And.left And.left
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w b).mpr (.inr (.inl ⟨rfl,ne⟩)))
    simp [t.ab.symm,t.bc] at bad
  · intro h
    refine ⟨z,fun i hi => ?_⟩
    rw [t.labels] at hi
    simp only [h,ne_eq,not_true_eq_false,and_false,false_or] at hi
    exact hi.imp And.left And.left
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w a).mpr (.inl ⟨rfl,ne⟩))
    simp [t.ab,t.ac] at bad
  intro h
  refine ⟨z,fun i hi => ?_⟩
  rw [t.labels] at hi
  simp only [h,ne_eq,not_true_eq_false,and_false,false_or] at hi
  exact hi.imp And.left And.left

theorem rim (w : Simplex) : mark (t.f w) ∈ rimCells a b c ↔ w ∈ sides := by
  obtain ⟨h,k,l⟩ := t.step w
  simp only [rimCells,mem_union,h,k,l,sides,mem_setOf_eq,or_assoc]
  exact or_left_comm

theorem endpoint (w : Simplex) :
    mark (t.f w) ∈ ends b c ↔ w.val.1 = 1 ∨ w.val.2 = 1 := by
  obtain ⟨u,v,_⟩ := w.property
  constructor
  · rintro (h|h)
    · change mark (t.f w) = {b} at h
      have s := (t.step w).1.mp (by rw [h]; simp [line])
      have r := (t.step w).2.2.mp (by rw [h]; simp [line])
      left
      linarith
    change mark (t.f w) = {c} at h
    have s := (t.step w).2.1.mp (by rw [h]; simp [line])
    have r := (t.step w).2.2.mp (by rw [h]; simp [line])
    right
    linarith
  rintro (e|e)
  · left
    ext i
    have h : w.val.2 = 0 := by linarith [w.property.2.2]
    simp [t.labels,e,h]
  right
  ext i
  have h : w.val.1 = 0 := by linarith [w.property.2.2]
  simp [t.labels,e,h]

theorem preimage {L : Set (Set Vtx)} (sub : L ⊆ face a b c) {U : Set Simplex}
    (h : ∀ w, mark (t.f w) ∈ L ↔ w ∈ U) : t.f '' U = mark ⁻¹' L := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (h w).mpr hw
  intro hx
  have hf : x ∈ range t.f := by rw [t.image]; exact sub hx
  obtain ⟨w,rfl⟩ := hf
  exact ⟨w,(h w).mp hx,rfl⟩

include t in
theorem triangle : Triangle (mark ⁻¹' face a b c) (mark ⁻¹' rimCells a b c) :=
  ⟨t.f,t.emb,t.image,t.preimage rim_sub t.rim⟩

end Chart

/-- The same coordinate, x minus y, parametrizes either path from c to b. -/
def path (legs : Bool) (s : Side) : Simplex :=
  ⟨if legs then (max s.val 0,max (-s.val) 0) else ((1+s.val)/2,(1-s.val)/2),by
    obtain ⟨l,u⟩ := s.property
    cases legs
    · dsimp
      exact ⟨by linarith,by linarith,by linarith⟩
    dsimp
    rcases le_total 0 s.val with h|h
    · rw [max_eq_left h,max_eq_right (by linarith)]
      exact ⟨h,le_rfl,by linarith⟩
    rw [max_eq_right h,max_eq_left (by linarith)]
    exact ⟨le_rfl,by linarith,by linarith⟩⟩

theorem path_cont (legs : Bool) : Continuous (path legs) := by
  cases legs <;> unfold path <;> dsimp <;> fun_prop

theorem path_diff (legs : Bool) (s : Side) :
    (path legs s).val.1 - (path legs s).val.2 = s.val := by
  cases legs
  · dsimp [path]; ring
  dsimp [path]
  rcases le_total 0 s.val with h|h
  · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
  rw [max_eq_right h,max_eq_left (by linarith),zero_sub,neg_neg]

theorem path_inj (legs : Bool) : Injective (path legs) := by
  intro x y e
  apply Subtype.ext
  rw [← path_diff legs x,e,path_diff]

theorem path_range (legs : Bool) (w : Simplex) :
    w ∈ range (path legs) ↔
    if legs then w.val.1 = 0 ∨ w.val.2 = 0 else w.val.1 + w.val.2 = 1 := by
  constructor
  · rintro ⟨s,rfl⟩
    cases legs
    · dsimp [path]; ring
    dsimp [path]
    rcases le_total 0 s.val with h|h
    · exact .inr (max_eq_right (by linarith))
    exact .inl (max_eq_right h)
  intro h
  obtain ⟨l,u,b⟩ := w.property
  refine ⟨⟨w.val.1-w.val.2,by constructor <;> linarith⟩,Subtype.ext ?_⟩
  cases legs
  · dsimp at h
    apply Prod.ext <;> dsimp [path] <;> linarith
  dsimp [path]
  dsimp at h
  rcases h with e|e
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    apply Prod.ext <;> dsimp <;> linarith
  rw [max_eq_left (by linarith),max_eq_right (by linarith)]
  apply Prod.ext <;> dsimp <;> linarith

theorem inside_path (legs : Bool) (s : Side) :
    s ∈ inside ↔ ¬ ((path legs s).val.1 = 1 ∨ (path legs s).val.2 = 1) := by
  obtain ⟨a,b,c⟩ := (path legs s).property
  have h := path_diff legs s
  rw [inside,mem_setOf_eq,abs_lt,not_or]
  constructor
  · rintro ⟨l,u⟩
    exact ⟨by intro; linarith,by intro; linarith⟩
  rintro ⟨l,u⟩
  exact ⟨by by_contra!; apply u; linarith,by by_contra!; apply l; linarith⟩

namespace Chart
variable (t : Chart mark a b c)

theorem path_image (legs : Bool) :
    range (t.f ∘ path legs) = mark ⁻¹' seamCells legs a b c := by
  rw [range_comp]
  apply t.preimage ((seam_sub legs).trans rim_sub)
  intro w
  obtain ⟨h,k,l⟩ := t.step w
  rw [path_range]
  cases legs <;> simp [seamCells,h,k,l,or_comm]

theorem inside_image (legs : Bool) : (t.f ∘ path legs) '' inside =
    mark ⁻¹' (seamCells legs a b c \ ends b c) := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    have mem : (t.f ∘ path legs) s ∈ mark ⁻¹' seamCells legs a b c := by
      rw [← t.path_image]
      exact mem_range_self _
    exact ⟨mem,fun e => (inside_path legs s).mp hs ((t.endpoint _).mp e)⟩
  rintro ⟨hx,ne⟩
  have m : x ∈ range (t.f ∘ path legs) := by rw [t.path_image]; exact hx
  obtain ⟨s,rfl⟩ := m
  exact ⟨s,(inside_path legs s).mpr (fun h => ne ((t.endpoint _).mpr h)),rfl⟩

/-- Incidences sufficient for a simplicial join. All three conditions
are stated on sets of cells, with the endpoints explicitly retained. -/
structure Join (legs : Bool) (a b c : Vtx) (A E F G H : Set (Set Vtx)) : Prop where
  common : A ∩ F = seamCells legs a b c
  onBoundary : seamCells legs a b c ⊆ E ∩ G
  remaining : H = (E ∪ G) \ (seamCells legs a b c \ ends b c)

def arcData {legs : Bool} {A E F G H : Set (Set Vtx)} (t : Chart mark a b c)
    (j : Join legs a b c A E F G H) :
    ArcData (mark ⁻¹' A) (mark ⁻¹' E) (mark ⁻¹' F) (mark ⁻¹' G) (mark ⁻¹' H) where
  arc := t.f ∘ path legs
  emb := t.emb.comp ((path_cont legs).isClosedEmbedding (path_inj legs)).isEmbedding
  meet := by rw [t.path_image,← preimage_inter,j.common]
  shared := by rw [t.path_image]; exact preimage_mono j.onBoundary
  result := by rw [t.inside_image,j.remaining]; rfl

end Chart
end Simplicial

namespace Rules
open Simplicial
variable {P : Type} {R₀ : Rules P} {Vtx : Type*}
  {mark : X → Set Vtx} {cells border : P → Set (Set Vtx)}

/-- Each cut is described by cells. A chord is one edge and a peeled
triangle meets its complement in two sides. Only the triangle charts
relate the point labels to the ambient topology. -/
structure Labeled (R₀ : Rules P) (mark : X → Set Vtx)
    (cells border : P → Set (Set Vtx)) : Prop where
  one : ∀ p, (R₀.sk p).f = 1 →
    ∃ a b c, Nonempty (Chart mark a b c) ∧
      cells p = face a b c ∧ border p = rimCells a b c
  chord : ∀ p e C, (R₀.sk p).Chord e → R₀.split p e C → C.n = 2 →
    ∃ i j : Fin C.n, i ≠ j ∧ cells p = cells (C.pieces i) ∪ cells (C.pieces j) ∧
      ∃ a b c, Nonempty (Chart mark a b c) ∧ Chart.Join false a b c
        (cells (C.pieces i)) (border (C.pieces i))
        (cells (C.pieces j)) (border (C.pieces j)) (border p)
  peel : ∀ p e t q, (R₀.sk p).d₁ (atom e) = atom t → (R₀.sk p).FreeCorner t →
    R₀.peel p e t q → ∃ a b c, Nonempty (Chart mark a b c) ∧
      cells p = cells q ∪ face a b c ∧ Chart.Join true a b c
        (cells q) (border q) (face a b c) (rimCells a b c) (border p)

theorem Labeled.realize (h : R₀.Labeled mark cells border) :
    R₀.ArcRealization (fun p => mark ⁻¹' cells p) (fun p => mark ⁻¹' border p) := by
  constructor
  · intro p z
    obtain ⟨a,b,c,⟨t⟩,i,j⟩ := h.one p z
    rw [i,j]
    exact t.triangle
  · intro p e C k u n
    obtain ⟨i,j,ne,eq,a,b,c,⟨t⟩,join⟩ := h.chord p e C k u n
    exact ⟨i,j,ne,by rw [eq]; rfl,⟨t.arcData join⟩⟩
  intro p e t q he free part
  obtain ⟨a,b,c,⟨f⟩,eq,join⟩ := h.peel p e t q he free part
  exact ⟨_,_,f.triangle,by rw [eq]; rfl,⟨f.arcData join⟩⟩

theorem Labeled.parametrized [T2Space X] (h : R₀.Labeled mark cells border)
    (p : P) (one : (R₀.sk p).chi = 1)
    {a : T → X} (ea : IsEmbedding a) (im : range a = mark ⁻¹' border p) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ range f = mark ⁻¹' cells p ∧
      ∀ s, f (diskBoundary s) = a s :=
  h.realize.parametrized p one ea im
end Rules

end
end WeakSakuma.Terminal
end

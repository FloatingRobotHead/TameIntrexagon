module

public import Winding
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Pushing a disk off a boundary while fixing its rim

A chart is a closed box. Its bottom face lies on the boundary and the
other points lie off the boundary. We use only the interior of the image
in the ambient space. A protected closed set may meet the face in any
closed subset. Its preimage is among the points kept fixed, so no
choice of straightening coordinates along a prescribed curve is needed.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

abbrev HalfBox := (I × I) × I

variable {X : Type*} [TopologicalSpace X]

/-- Every boundary point has a relative neighborhood given by a closed
half-box. Different boxes can use unrelated coordinates. -/
def HasHalfBoxes (B : Set X) : Prop :=
  ∀ x ∈ B, ∃ j : HalfBox → X, IsEmbedding j ∧
    x ∈ interior (range j) ∧ ∀ p, j p ∈ B ↔ p.2 = 0

namespace BoundaryPush

theorem fiber_dist (a : I × I) (s t : I) :
    dist (a,s) (a,t) = |s.val - t.val| := by
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Subtype.dist_eq,Real.dist_eq]

/-- Move by half the distance to the protected set. The top of the
box is protected, so the move stays inside the box. -/
def rise (S : Set HalfBox) (top : ∀ a, (a,(1 : I)) ∈ S) (p : HalfBox) : HalfBox :=
  (p.1,⟨p.2.val + infDist p S / 2,by
    have nn : 0 ≤ infDist p S := infDist_nonneg
    have b : infDist p S ≤ dist p (p.1,(1:I)) := infDist_le_dist_of_mem (top _)
    have eq : dist p (p.1,(1:I)) = |p.2.val - 1| := fiber_dist p.1 p.2 1
    rw [eq,abs_of_nonpos (sub_nonpos.mpr p.2.property.2)] at b
    constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

variable {S : Set HalfBox} (top : ∀ a, (a,(1 : I)) ∈ S)

theorem rise_cont : Continuous (rise S top) :=
  continuous_fst.prodMk ((continuous_snd.subtype_val.add
    ((continuous_infDist_pt S).div_const (2:ℝ))).subtype_mk _)

theorem rise_fixed {p : HalfBox} (m : p ∈ S) : rise S top p = p := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change p.2.val + infDist p S / 2 = p.2.val
  rw [infDist_zero_of_mem m,zero_div,add_zero]

theorem rise_strict (a : I × I) (s t : I) (lt : s.val < t.val) :
    (rise S top (a,s)).2.val < (rise S top (a,t)).2.val := by
  have b : infDist (a,s) S ≤ infDist (a,t) S + dist (a,s) (a,t) :=
    infDist_le_infDist_add_dist
  rw [fiber_dist,abs_of_neg (sub_neg.mpr lt)] at b
  change s.val + infDist (a,s) S / 2 < t.val + infDist (a,t) S / 2
  linarith

theorem rise_inj : Injective (rise S top) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ e
  have ab : a = b := congrArg Prod.fst e
  subst b
  have eq := congrArg (fun p : HalfBox => p.2.val) e
  rcases lt_trichotomy s.val t.val with l|h|g
  · exact ((rise_strict top a s t l).ne eq).elim
  · exact Prod.ext rfl (Subtype.ext h)
  exact ((rise_strict top a t s g).ne eq.symm).elim

theorem on_bottom (cl : IsClosed S) {p : HalfBox} (h : (rise S top p).2 = 0) :
    p.2 = 0 ∧ p ∈ S := by
  have eq : p.2.val + infDist p S / 2 = 0 := congrArg Subtype.val h
  have nn : 0 ≤ infDist p S := infDist_nonneg
  constructor
  · apply Subtype.ext
    change p.2.val = 0
    linarith [p.2.property.1]
  apply (cl.mem_iff_infDist_zero ⟨_,top (0,0)⟩).mpr
  linarith [p.2.property.1]

variable [T2Space X]

/-- The extension is an embedding because both image pieces are
closed and the fixed part of the chart contains its frontier. -/
theorem extend_box {j : HalfBox → X} (ej : IsEmbedding j)
    {r : HalfBox → HalfBox} (cr : Continuous r) (ir : Injective r)
    (front : ∀ p, j p ∉ interior (range j) → r p = p) :
    ∃ g : X → X, IsClosedEmbedding g ∧ (∀ p, g (j p) = j (r p)) ∧
      ∀ x, x ∉ interior (range j) → g x = x := by
  let g : X → X := extend j (j ∘ r) id
  have inBox (p) : g (j p) = j (r p) := ej.injective.extend_apply _ _ p
  have out (x) (h : x ∉ interior (range j)) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox,front p h]
    exact extend_apply' (f := j) (j ∘ r) id x a
  have cg : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro A ca
    have eq : g ⁻¹' A = (A \ interior (range j)) ∪ j '' ((j ∘ r) ⁻¹' A) := by
      ext x
      constructor
      · intro a
        change g x ∈ A at a
        by_cases h : x ∈ interior (range j)
        · obtain ⟨p,rfl⟩ := interior_subset h
          exact .inr ⟨p,by rw [inBox] at a; exact a,rfl⟩
        rw [out x h] at a
        exact .inl ⟨a,h⟩
      rintro (⟨a,h⟩|⟨p,b,rfl⟩)
      · rw [mem_preimage,out x h]; exact a
      rw [mem_preimage,inBox]; exact b
    rw [eq]
    exact (ca.sdiff isOpen_interior).union
      (ej.continuous.isClosedMap _ (ca.preimage (ej.continuous.comp cr)))
  have inj : Injective g := by
    intro x y e
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox] at e
      by_cases b : y ∈ range j
      · obtain ⟨q,rfl⟩ := b
        rw [inBox] at e
        exact congrArg j (ir (ej.injective e))
      rw [out y (fun h => b (interior_subset h))] at e
      exact (b ⟨_,e⟩).elim
    rw [out x (fun h => a (interior_subset h))] at e
    by_cases b : y ∈ range j
    · obtain ⟨q,rfl⟩ := b
      rw [inBox] at e
      exact (a ⟨_,e.symm⟩).elim
    rw [out y (fun h => b (interior_subset h))] at e
    exact e
  have closed : IsClosedMap g := by
    intro A ca
    have eq : g '' A = (A \ interior (range j)) ∪ (j ∘ r) '' (j ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨y,a,rfl⟩
        by_cases h : y ∈ interior (range j)
        · obtain ⟨p,rfl⟩ := interior_subset h
          exact .inr ⟨p,a,(inBox _).symm⟩
        rw [out y h]
        exact .inl ⟨a,h⟩
      rintro (⟨a,h⟩|⟨p,b,rfl⟩)
      · exact ⟨_,a,out _ h⟩
      exact ⟨_,b,inBox _⟩
    rw [eq]
    exact (ca.sdiff isOpen_interior).union
      ((ej.continuous.comp cr).isClosedMap _ (ca.preimage ej.continuous))
  exact ⟨g,.of_continuous_injective_isClosedMap cg inj closed,inBox,out⟩


/-- If a point still lands in the boundary, it has not moved, and
in the prescribed region it must belong to the protected set. -/
def Cleared (B C U : Set X) : Prop :=
  ∃ g : X → X, IsClosedEmbedding g ∧ EqOn g id C ∧
    ∀ x, g x ∈ B → g x = x ∧ (x ∈ U → x ∈ C)

variable {B C U V : Set X}

theorem local_push {j : HalfBox → X} (ej : IsEmbedding j)
    (bottom : ∀ p, j p ∈ B ↔ p.2 = 0) (hc : IsClosed C) :
    Cleared B C (interior (range j)) := by
  let S : Set HalfBox := ({p | p.2 = 1} ∪ j ⁻¹' C) ∪ j ⁻¹' (interior (range j))ᶜ
  have top : ∀ a, (a,(1:I)) ∈ S := fun _ => .inl (.inl rfl)
  have closed : IsClosed S := ((isClosed_eq continuous_snd continuous_const).union
    (hc.preimage ej.continuous)).union (isOpen_interior.isClosed_compl.preimage ej.continuous)
  have fix (p) (h : j p ∉ interior (range j)) : rise S top p = p :=
    rise_fixed top (.inr h)
  obtain ⟨g,eg,inside,outside⟩ := extend_box ej (rise_cont top) (rise_inj top) fix
  refine ⟨g,eg,?_,?_⟩
  · intro x hx
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      exact (inside p).trans (congrArg j (rise_fixed top (.inl (.inr hx))))
    exact outside _ (fun h => a (interior_subset h))
  intro x hx
  by_cases a : x ∈ interior (range j)
  · obtain ⟨p,rfl⟩ := interior_subset a
    rw [inside,bottom] at hx
    obtain ⟨h0,hS⟩ := on_bottom top closed hx
    refine ⟨(inside p).trans (congrArg j (rise_fixed top hS)),fun _ => ?_⟩
    rcases hS with (h1 | hC) | h
    · exact (zero_ne_one (h0.symm.trans h1)).elim
    · exact hC
    exact (h a).elim
  exact ⟨outside x a,fun h => (a h).elim⟩

omit [T2Space X] in
theorem Cleared.mono (h : Cleared B C V) (le : U ⊆ V) : Cleared B C U := by
  obtain ⟨f,e,fix,ok⟩ := h
  exact ⟨f,e,fix,fun x hx => ⟨(ok x hx).1,fun a => (ok x hx).2 (le a)⟩⟩

omit [T2Space X] in
theorem Cleared.union (l : Cleared B C U) (r : Cleared B C V) : Cleared B C (U ∪ V) := by
  obtain ⟨f,ef,fixf,hf⟩ := l
  obtain ⟨g,eg,fixg,hg⟩ := r
  refine ⟨g ∘ f,eg.comp ef,?_,?_⟩
  · intro x hx
    change g (f x) = x
    rw [show f x = x from fixf hx]
    exact fixg hx
  intro x h
  obtain ⟨eq,hr⟩ := hg (f x) h
  have h' : f x ∈ B := eq ▸ (show g (f x) ∈ B from h)
  obtain ⟨same,hl⟩ := hf x h'
  rw [same] at hr
  exact ⟨eq.trans same,fun a => a.elim hl hr⟩

/-- Choose finitely many local pushes by compact induction. -/
theorem compact_push (hb : IsCompact B) (hc : IsClosed C) (charts : HasHalfBoxes B) :
    Cleared B C B := by
  refine hb.induction_on (p := Cleared B C) ?_ (fun _ _ le h => h.mono le)
    (fun _ _ h k => h.union k) ?_
  · exact ⟨id,.id,fun _ _ => rfl,fun _ _ => ⟨rfl,fun h => h.elim⟩⟩
  intro x hx
  obtain ⟨j,ej,mem,face⟩ := charts x hx
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds mem),local_push ej face hc⟩

end BoundaryPush

variable [T2Space X] {B C : Set X}

/-- The boundary can be pushed off itself relative to an arbitrary closed
subset. No local straightening of this subset is required. -/
theorem boundary_push_compact (hb : IsCompact B) (hc : IsClosed C)
    (charts : HasHalfBoxes B) :
    ∃ g : X → X, IsClosedEmbedding g ∧ EqOn g id C ∧ ∀ x, x ∉ C → g x ∉ B := by
  obtain ⟨g,e,fix,ok⟩ := BoundaryPush.compact_push hb hc charts
  refine ⟨g,e,fix,?_⟩
  intro x notC hit
  obtain ⟨h,k⟩ := ok x hit
  exact notC (k (h ▸ hit))

theorem boundary_push [CompactSpace X] (hb : IsClosed B) (hc : IsClosed C)
    (charts : HasHalfBoxes B) :
    ∃ g : X → X, IsClosedEmbedding g ∧ EqOn g id C ∧ ∀ x, x ∉ C → g x ∉ B :=
  boundary_push_compact hb.isCompact hc charts

/-- A disk with prescribed boundary becomes proper. Its initial interior
may meet the boundary anywhere, even along the entire surface. -/
theorem push_disk_compact (hb : IsCompact B) (charts : HasHalfBoxes B)
    {f : StandardDisk → X} (hf : IsEmbedding f) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = f (diskBoundary s)) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∉ B := by
  have c : IsClosed (range (f ∘ diskBoundary)) :=
    (isCompact_range (hf.continuous.comp boundary_emb.continuous)).isClosed
  obtain ⟨g,eg,fix,out⟩ := boundary_push_compact hb c charts
  refine ⟨g ∘ f,eg.comp (hf.continuous.isClosedEmbedding hf.injective),
    fun s => fix (mem_range_self s),?_⟩
  intro z hz
  apply out
  rintro ⟨s,eq⟩
  have edge : diskBoundary s = z := hf.injective eq
  rw [← edge,diskBoundary,diskPoint_norm] at hz
  simp at hz

theorem push_disk [CompactSpace X] (hb : IsClosed B) (charts : HasHalfBoxes B)
    {f : StandardDisk → X} (hf : IsEmbedding f) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = f (diskBoundary s)) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∉ B :=
  push_disk_compact hb.isCompact charts hf

abbrev HalfSpace3 := ↥({y : (ℝ × ℝ) × ℝ | 0 ≤ y.2} : Set ((ℝ × ℝ) × ℝ))

/-- A local coordinate system carrying the indicated set to the plane. -/
def BoundaryChartAt (B : Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X HalfSpace3, x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ B ↔ (e y).val.2 = 0

/-- The only coordinate assumption is the usual half-space chart
at each boundary point, carrying the boundary to the horizontal plane. -/
def HasBoundaryCharts (B : Set X) : Prop :=
  ∀ x ∈ B, BoundaryChartAt B x

namespace BoundaryPush
def line (c r : ℝ) (t : I) := c + (2*r*t.val - r)

theorem line_cont (c r : ℝ) : Continuous (line c r) :=
  continuous_const.add ((continuous_const.mul continuous_subtype_val).sub continuous_const)

theorem line_inj (c : ℝ) {r : ℝ} (hr : 0 < r) : Injective (line c r) := by
  intro s t e
  apply Subtype.ext
  apply mul_left_cancel₀ (show (2:ℝ)*r ≠ 0 from mul_ne_zero (by norm_num) hr.ne')
  unfold line at e
  linarith

theorem line_le (c : ℝ) {r : ℝ} (hr : 0 < r) (t : I) :
    dist (line c r t) c ≤ r := by
  rw [Real.dist_eq,abs_le]
  unfold line
  have positive := mul_nonneg hr.le t.property.1
  have bound := mul_le_mul_of_nonneg_left t.property.2 hr.le
  constructor <;> linarith

theorem line_range {c r x : ℝ} (hr : 0 < r) (h : dist x c < r) :
    ∃ t : I, line c r t = x := by
  rw [Real.dist_eq,abs_lt] at h
  have pos : 0 < 2*r := by linarith
  refine ⟨⟨(x-c+r)/(2*r),div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩,?_⟩
  change c + (2*r*((x-c+r)/(2*r)) - r) = x
  rw [mul_div_cancel₀ _ pos.ne']
  ring

def box (c : HalfSpace3) {r : ℝ} (hr : 0 < r) (p : HalfBox) : HalfSpace3 :=
  ⟨((line c.val.1.1 r p.1.1,line c.val.1.2 r p.1.2),r*p.2.val),
    mul_nonneg hr.le p.2.property.1⟩

theorem box_cont (c : HalfSpace3) {r : ℝ} (hr : 0 < r) : Continuous (box c hr) :=
  ((((line_cont _ _).comp continuous_fst.fst).prodMk
    ((line_cont _ _).comp continuous_fst.snd)).prodMk
    (continuous_const.mul continuous_snd.subtype_val)).subtype_mk _

theorem box_inj (c : HalfSpace3) {r : ℝ} (hr : 0 < r) : Injective (box c hr) := by
  intro p q e
  refine Prod.ext (Prod.ext (line_inj c.val.1.1 hr ?_) (line_inj c.val.1.2 hr ?_))
    (Subtype.ext (mul_left_cancel₀ hr.ne' ?_))
  · exact congrArg (fun y : HalfSpace3 => y.val.1.1) e
  · exact congrArg (fun y : HalfSpace3 => y.val.1.2) e
  · exact congrArg (fun y : HalfSpace3 => y.val.2) e

theorem box_le (c : HalfSpace3) (hc : c.val.2 = 0)
    {r : ℝ} (hr : 0 < r) (p) : dist (box c hr p) c ≤ r := by
  rw [Subtype.dist_eq,Prod.dist_eq,Prod.dist_eq]
  refine max_le (max_le (line_le _ hr _) (line_le _ hr _)) ?_
  rw [hc,Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ (box c hr p).val.2 from (box c hr p).property)]
  exact (mul_le_mul_of_nonneg_left p.2.property.2 hr.le).trans_eq (mul_one _)

theorem box_range (c : HalfSpace3) (hc : c.val.2 = 0)
    {r : ℝ} (hr : 0 < r) : ball c r ⊆ range (box c hr) := by
  intro x hx
  rw [mem_ball,Subtype.dist_eq,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hx
  obtain ⟨a,h⟩ := hx
  obtain ⟨s,hs⟩ := line_range hr a.1
  obtain ⟨t,ht⟩ := line_range hr a.2
  have pos : 0 ≤ x.val.2 := x.property
  rw [hc,Real.dist_eq,sub_zero,abs_of_nonneg pos] at h
  refine ⟨((s,t),⟨x.val.2 / r,div_nonneg pos hr.le,
      (div_le_iff₀ hr).mpr (by linarith)⟩),Subtype.ext (Prod.ext (Prod.ext hs ht) ?_)⟩
  exact mul_div_cancel₀ _ hr.ne'

theorem box_boundary (c : HalfSpace3) {r : ℝ} (hr : 0 < r) (p) :
    (box c hr p).val.2 = 0 ↔ p.2 = 0 := by
  change r * p.2.val = 0 ↔ p.2 = 0
  rw [mul_eq_zero,or_iff_right hr.ne']
  exact ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩

end BoundaryPush
open BoundaryPush

theorem HasBoundaryCharts.boxes (charts : HasBoundaryCharts B) : HasHalfBoxes B := by
  intro x hx
  obtain ⟨e,src,base⟩ := charts x hx
  have bot := (base x src).mp hx
  obtain ⟨d,hd,inTarget⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source src)
  have pos : 0 < d/2 := half_pos hd
  let k := box (e x) pos
  have mem (p : HalfBox) : k p ∈ e.target :=
    inTarget (mem_ball.mpr ((box_le _ bot pos p).trans_lt (half_lt_self hd)))
  let j := e.symm ∘ k
  have cj : Continuous j := e.symm.continuousOn.comp_continuous (box_cont _ pos) mem
  have ij : Injective j := by
    intro p q h
    exact box_inj _ pos (e.symm.injOn (mem p) (mem q) h)
  refine ⟨j,(cj.isClosedEmbedding ij).isEmbedding,?_,?_⟩
  · have op := e.continuousOn.isOpen_inter_preimage e.open_source
      (show IsOpen (ball (e x) (d/2)) from isOpen_ball)
    refine interior_maximal ?_ op ⟨src,mem_ball_self pos⟩
    intro y hy
    obtain ⟨p,eq⟩ := box_range _ bot pos hy.2
    exact ⟨p,(congrArg e.symm eq).trans (e.left_inv hy.1)⟩
  intro p
  change e.symm (k p) ∈ B ↔ p.2 = 0
  rw [base _ (e.map_target (mem p)),e.right_inv (mem p)]
  exact box_boundary _ pos p

theorem push_disk_of_charts [CompactSpace X] (hb : IsClosed B) (charts : HasBoundaryCharts B)
    {f : StandardDisk → X} (hf : IsEmbedding f) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = f (diskBoundary s)) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∉ B :=
  push_disk hb charts.boxes hf


section Frontier

omit [T2Space X]

abbrev HalfSpace2 := ↥({p : ℝ × ℝ | 0 ≤ p.2} : Set (ℝ × ℝ))
abbrev Quadrant3 := ↥({p : HalfSpace2 × ℝ | 0 ≤ p.2} : Set (HalfSpace2 × ℝ))

/-- Flattening a corner by splitting at its diagonal. Both faces of
the quadrant become parts of a single horizontal plane. -/
def flattenCorner : Quadrant3 ≃ₜ HalfSpace3 where
  toFun p := ⟨((p.val.1.val.1,p.val.1.val.2 - p.val.2),min p.val.1.val.2 p.val.2),
    le_min (show 0 ≤ p.val.1.val.2 from p.val.1.property) (show 0 ≤ p.val.2 from p.property)⟩
  invFun p := ⟨(⟨(p.val.1.1,p.val.2 + max p.val.1.2 0),
    add_nonneg (show 0 ≤ p.val.2 from p.property) (le_max_right _ _)⟩,p.val.2 + max (-p.val.1.2) 0),
      add_nonneg (show 0 ≤ p.val.2 from p.property) (le_max_right _ _)⟩
  left_inv := by
    rintro ⟨⟨⟨⟨x,y⟩,hy⟩,z⟩,hz⟩
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_)
    · change min y z + max (y-z) 0 = y
      rcases le_total y z with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
      rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
    change min y z + max (-(y-z)) 0 = z
    rw [neg_sub]
    rcases le_total y z with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  right_inv := by
    rintro ⟨⟨⟨x,d⟩,t⟩,ht⟩
    refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) ?_)
    · change t + max d 0 - (t + max (-d) 0) = d
      rcases le_total d 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    change min (t + max d 0) (t + max (-d) 0) = t
    rcases le_total d 0 with h|h
    · rw [max_eq_right h,add_zero,min_eq_left (le_add_of_nonneg_right (le_max_right _ _))]
    rw [max_eq_right (neg_nonpos.mpr h),add_zero,
      min_eq_right (le_add_of_nonneg_right (le_max_right _ _))]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    fun_prop

theorem flattenCorner_boundary (p : Quadrant3) :
    (flattenCorner p).val.2 = 0 ↔ p.val.1.val.2 = 0 ∨ p.val.2 = 0 := by
  change min p.val.1.val.2 p.val.2 = 0 ↔ _
  constructor
  · rcases le_total p.val.1.val.2 p.val.2 with h|h
    · rw [min_eq_left h]; exact Or.inl
    rw [min_eq_right h]; exact Or.inr
  intro h
  exact le_antisymm (h.elim (fun k => (min_le_left _ _).trans_eq k)
    (fun k => (min_le_right _ _).trans_eq k)) (le_min (show 0 ≤ p.val.1.val.2 from p.val.1.property) (show 0 ≤ p.val.2 from p.property))

variable {Y : Type*} [TopologicalSpace Y] {D : Set Y} {x : X}

/-- Pull a boundary chart back across a local coordinate change. -/
theorem BoundaryChartAt.pullback {e : OpenPartialHomeomorph X Y} (src : x ∈ e.source)
    (base : ∀ p ∈ e.source, p ∈ B ↔ e p ∈ D) (h : BoundaryChartAt D (e x)) :
    BoundaryChartAt B x := by
  obtain ⟨c,hc,eq⟩ := h
  exact ⟨e.trans c,⟨src,hc⟩,fun p hp => (base _ hp.1).trans (eq _ hp.2)⟩

/-- Transfer from a homeomorphic subspace model. The boundary condition
is needed only on the open set U. In the tower, this permits discarding
all the closed patches that do not meet x. -/
theorem BoundaryChartAt.of_subspace {A U : Set X} (op : IsOpen U) (u : x ∈ U)
    (sub : U ⊆ A) (e : ↥A ≃ₜ Y) (base : ∀ p : ↥A, p.val ∈ U → (p.val ∈ B ↔ e p ∈ D))
    (h : BoundaryChartAt D (e ⟨x,sub u⟩)) : BoundaryChartAt B x := by
  letI : Nonempty ↥U := ⟨⟨x,u⟩⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  have openIncl : IsOpenEmbedding (inclusion sub) :=
    .inclusion sub (op.preimage continuous_subtype_val)
  let j := openIncl.toOpenPartialHomeomorph (inclusion sub)
  let f := (i.symm.trans j).trans e.toOpenPartialHomeomorph
  have mem : x ∈ i.symm.source := i.map_source (show (⟨x,u⟩ : U) ∈ i.source from mem_univ _)
  have inv : i.symm x = ⟨x,u⟩ := i.left_inv (show (⟨x,u⟩ : U) ∈ i.source from mem_univ _)
  refine BoundaryChartAt.pullback (e := f) (D := D)
    ⟨⟨mem,mem_univ _⟩,mem_univ _⟩ ?_ ?_
  · intro p hp
    have eq : (i.symm p).val = p := i.right_inv hp.1.1
    exact (iff_of_eq (congrArg (· ∈ B) eq.symm)).trans
      (base (inclusion sub (i.symm p)) (i.symm p).property)
  change BoundaryChartAt D (e (inclusion sub (i.symm x)))
  rw [inv]
  exact h


/-- Restrict a coordinate change to matching subsets. The sets need
not be open. The new source and target are open in their subspaces. -/
theorem restrict_chart {S : Set X} {T : Set Y} {z : ↥S}
    (e : OpenPartialHomeomorph X Y) (hz : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ S ↔ e p ∈ T) :
    ∃ f : OpenPartialHomeomorph ↥S ↥T, z ∈ f.source ∧
      ∀ p ∈ f.source, p.val ∈ e.source ∧ (f p).val = e p.val := by
  classical
  let t : ↥T := ⟨e z.val,(cut _ hz).mp z.property⟩
  let u : ↥S → ↥T := fun p => if h : e p.val ∈ T then ⟨e p.val,h⟩ else t
  let v : ↥T → ↥S := fun q => if h : e.symm q.val ∈ S then ⟨e.symm q.val,h⟩ else z
  have ueq (p : ↥S) (h : p.val ∈ e.source) : (u p).val = e p.val := by
    simp only [u,dif_pos ((cut p.val h).mp p.property)]
  have veq (q : ↥T) (h : q.val ∈ e.target) : (v q).val = e.symm q.val := by
    have m : e.symm q.val ∈ S := (cut _ (e.map_target h)).mpr (by rw [e.right_inv h]; exact q.property)
    simp only [v,dif_pos m]
  have us : MapsTo u ((Subtype.val : S → X) ⁻¹' e.source) ((Subtype.val : T → Y) ⁻¹' e.target) := by
    intro p hp
    change (u p).val ∈ e.target
    rw [ueq _ hp]
    exact e.map_source hp
  have vt : MapsTo v ((Subtype.val : T → Y) ⁻¹' e.target) ((Subtype.val : S → X) ⁻¹' e.source) := by
    intro q hq
    change (v q).val ∈ e.source
    rw [veq _ hq]
    exact e.map_target hq
  let f : OpenPartialHomeomorph ↥S ↥T := {
    toFun := u
    invFun := v
    source := (Subtype.val : S → X) ⁻¹' e.source
    target := (Subtype.val : T → Y) ⁻¹' e.target
    map_source' := us
    map_target' := vt
    left_inv' := by
      intro p h
      apply Subtype.ext
      rw [veq _ (us h),ueq _ h,e.left_inv h]
    right_inv' := by
      intro q h
      apply Subtype.ext
      rw [ueq _ (vt h),veq _ h,e.right_inv h]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun p h => ueq p h)
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun q h => veq q h) }
  exact ⟨f,hz,fun p h => ⟨h,ueq p h⟩⟩

/-- The zero section has a plane chart off the original boundary D,
or a half-plane chart carrying D to its edge. -/
def SectionChart (D : Set Y) (y : Y) : Prop :=
  (∃ c : OpenPartialHomeomorph Y (ℝ × ℝ), y ∈ c.source ∧ Disjoint c.source D) ∨
  (∃ c : OpenPartialHomeomorph Y HalfSpace2, y ∈ c.source ∧
    ∀ p ∈ c.source, p ∈ D ↔ (c p).val.2 = 0)

/-- A product chart whose vertical coordinate cuts out the region S
gives a half-space chart there. The new boundary is the union of the
old boundary and the zero level, including their intersection. -/
theorem BoundaryChartAt.of_product {S : Set X} {F : Set ↥S} {z : ↥S}
    (e : OpenPartialHomeomorph X (Y × ℝ)) (hz : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ S ↔ 0 ≤ (e p).2)
    (base : ∀ p : ↥S, p.val ∈ e.source → (p ∈ F ↔ (e p.val).1 ∈ D ∨ (e p.val).2 = 0))
    (h : SectionChart D (e z.val).1) : BoundaryChartAt F z := by
  rcases h with ⟨c,hc,disj⟩|⟨c,hc,old⟩
  · let g := e.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
    have mem : z.val ∈ g.source := ⟨hz,hc,mem_univ _⟩
    obtain ⟨f,hf,fval⟩ := restrict_chart (z := z) (T := {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2})
      g mem (fun p hp => cut p hp.1)
    refine ⟨f,hf,?_⟩
    intro p hp
    obtain ⟨m,v⟩ := fval p hp
    rw [base p m.1,v]
    exact or_iff_right (disjoint_left.mp disj m.2.1)
  let g := e.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
  have mem : z.val ∈ g.source := ⟨hz,hc,mem_univ _⟩
  obtain ⟨f,hf,fval⟩ := restrict_chart (z := z) (T := {p : HalfSpace2 × ℝ | 0 ≤ p.2})
    g mem (fun p hp => cut p hp.1)
  refine ⟨f.trans flattenCorner.toOpenPartialHomeomorph,⟨hf,mem_univ _⟩,?_⟩
  intro p hp
  obtain ⟨m,v⟩ := fval p hp.1
  change p ∈ F ↔ (flattenCorner (f p)).val.2 = 0
  rw [base p m.1,old (e p.val).1 m.2.1,flattenCorner_boundary,v]
  rfl


/-- Form suitable for a local product given as a homeomorphism of open
subspaces, for instance the transverse coordinates on a union of stars. -/
theorem BoundaryChartAt.of_product_model {S U : Set X} {W : Set (Y × ℝ)}
    {F : Set ↥S} {z : ↥S} (op : IsOpen U) (hz : z.val ∈ U) (ow : IsOpen W)
    (e : ↥U ≃ₜ ↥W) (cut : ∀ p : ↥U, p.val ∈ S ↔ 0 ≤ (e p).val.2)
    (base : ∀ p : ↥U, ∀ hp : p.val ∈ S, (⟨p.val,hp⟩ : ↥S) ∈ F ↔
      (e p).val.1 ∈ D ∨ (e p).val.2 = 0)
    (h : SectionChart D (e ⟨z.val,hz⟩).val.1) : BoundaryChartAt F z := by
  letI : Nonempty ↥U := ⟨⟨z.val,hz⟩⟩
  letI : Nonempty ↥W := ⟨e ⟨z.val,hz⟩⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  let j := ow.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : W → Y × ℝ)
  let f := (i.symm.trans e.toOpenPartialHomeomorph).trans j
  have mem : z.val ∈ i.symm.source :=
    i.map_source (show (⟨z.val,hz⟩ : U) ∈ i.source from mem_univ _)
  have inv : i.symm z.val = ⟨z.val,hz⟩ :=
    i.left_inv (show (⟨z.val,hz⟩ : U) ∈ i.source from mem_univ _)
  refine BoundaryChartAt.of_product (D := D) f ⟨⟨mem,mem_univ _⟩,mem_univ _⟩ ?_ ?_ ?_
  · intro p hp
    have eq : (i.symm p).val = p := i.right_inv hp.1.1
    exact (iff_of_eq (congrArg (· ∈ S) eq.symm)).trans (cut _)
  · intro p hp
    have eq : (i.symm p.val).val = p.val := i.right_inv hp.1.1
    have sub : (i.symm p.val).val ∈ S := eq.symm ▸ p.property
    have same : (⟨(i.symm p.val).val,sub⟩ : ↥S) = p := Subtype.ext eq
    exact (iff_of_eq (congrArg (· ∈ F) same.symm)).trans (base _ sub)
  change SectionChart D (e (i.symm z.val)).val.1
  rw [inv]
  exact h

end Frontier
end
end WeakSakuma
end

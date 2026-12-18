module

public import Frontier
public import BoundaryPush

/-!
# The transverse chart from the ordinary edge link

The link of an edge is used in its unbounded conical realization. Only two
vertices of the smallest simplex are needed. A second transfer fixes the
coordinate of the first vertex. The total weight determines the other one.
The free coordinates lie in the cone on the link of this edge.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}

def showsFace (i w : V) (p y : V → ℝ) : Prop :=
  ∀ v, y v = 0 ↔ v ≠ i ∧ v ≠ w ∧ p v = 0

/-- The coordinates away from the edge are nonnegative, with arbitrary
total weight. Their support joined to the edge must span a simplex. -/
def cone (K : Tower.Complex V) (i w : V) : Set (V → ℝ) :=
  {p | p i = 0 ∧ p w = 0 ∧ (∀ v, 0 ≤ p v) ∧ ∃ y : ↥K.points, showsFace i w p y.val}

def coneBoundary (D : Set ↥K.points) (i w : V) : Set ↥(cone K i w) :=
  {p | ∃ y ∈ D, showsFace i w p.val y.val}

/-- The old boundary is a union of faces. Each edge has the usual plane
or half-plane charts on the cone over its link. -/
structure EdgeCharts (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  support : ∀ x y : ↥K.points, (∀ v, x.val v = 0 ↔ y.val v = 0) → (x ∈ D ↔ y ∈ D)
  edge : ∀ i w : V, i ≠ w → ∀ p : ↥(cone K i w), SectionChart (coneBoundary D i w) p


section Eliminate

variable [DecidableEq V] (i w : V) (a : ℝ)

def forget (y : V → ℝ) (v : V) : ℝ := if v = i ∨ v = w then 0 else y v

def restore (p : V → ℝ) (v : V) : ℝ :=
  p v + (if v = i then a else 0) + (if v = w then 1 - a - ∑ u, p u else 0)

omit [Fintype V] in
theorem continuous_forget : Continuous (forget i w) := by
  refine continuous_pi fun v => ?_
  unfold forget
  split
  · exact continuous_const
  · exact continuous_apply _

theorem continuous_restore : Continuous (restore i w a) := by
  refine continuous_pi fun v => ?_
  unfold restore
  split <;> split <;> fun_prop

theorem restore_sum (p : V → ℝ) : ∑ v, restore i w a p v = 1 := by
  simp [restore,Finset.sum_add_distrib]
  ring

theorem restore_forget (h : i ≠ w) (y : V → ℝ) (hi : y i = a) (hy : ∑ v, y v = 1) :
    restore i w a (forget i w y) = y := by
  have dec : y = fun v => forget i w y v + (if v = i then a else 0) +
      (if v = w then y w else 0) := by
    ext v
    by_cases e : v = i
    · subst v; simp [forget,h,hi]
    by_cases f : v = w
    · subst v; simp [forget,h.symm]
    simp [forget,e,f]
  have eq : ∑ v, forget i w y v + a + y w = 1 := by
    rw [dec] at hy
    simpa [Finset.sum_add_distrib] using hy
  have eval : 1 - a - ∑ v, forget i w y v = y w := by linarith
  unfold restore
  simpa only [restore,eval] using dec.symm

theorem forget_restore (p : ↥(cone K i w)) : forget i w (restore i w a p.val) = p.val := by
  ext v
  by_cases e : v = i
  · subst v; simp [forget,p.property.1]
  by_cases f : v = w
  · subst v; simp [forget,p.property.2.1]
  simp [forget,restore,e,f]

omit [Fintype V] in
theorem forget_shows (y : V → ℝ) (hi : 0 < y i) (hw : 0 < y w) :
    showsFace i w (forget i w y) y := by
  intro v
  by_cases e : v = i
  · subst v; simp [hi.ne']
  by_cases f : v = w
  · subst v; simp [hw.ne']
  simp [forget,e,f]

theorem forget_mem (y : ↥K.points) (hi : 0 < y.val i) (hw : 0 < y.val w) :
    forget i w y.val ∈ cone K i w := by
  refine ⟨by simp [forget],by simp [forget],?_,y,forget_shows i w _ hi hw⟩
  intro v
  unfold forget
  split
  · exact le_rfl
  exact K.nonneg _ y.property _

theorem restore_mem (p : ↥(cone K i w)) (hi : 0 < restore i w a p.val i)
    (hw : 0 < restore i w a p.val w) : restore i w a p.val ∈ K.points := by
  obtain ⟨y,h⟩ := p.property.2.2.2
  refine K.face _ y.property _ ?_ (restore_sum i w a _) ?_
  · intro v
    by_cases e : v = i
    · exact e.symm ▸ hi.le
    by_cases f : v = w
    · exact f.symm ▸ hw.le
    simpa [restore,e,f] using p.property.2.2.1 v
  · intro v hv
    obtain ⟨e,f,g⟩ := (h v).mp hv
    simp [restore,e,f,g]

end Eliminate


section SectionTransfer

variable [DecidableEq V] (A : Finset V) (hA : A.Nonempty) (a : ℝ) (i w : V)

def fixCoord (y : V → ℝ) := shift A w y (a - y i)

def fixHeight (y : V → ℝ) := shift A w y (-height A hA a y)

omit [Fintype V] in
theorem continuous_fixCoord : Continuous (fixCoord A a i w) :=
  continuous_shift A w continuous_id (continuous_const.sub (continuous_apply i))

omit [Fintype V] in
theorem continuous_fixHeight : Continuous (fixHeight A hA a w) :=
  continuous_shift A w continuous_id (continuous_height A hA a).neg

omit [Fintype V] in
theorem fixCoord_apply (hi : i ∈ A) (hw : w ∉ A) (y : V → ℝ) : fixCoord A a i w y i = a := by
  unfold fixCoord
  rw [shift_active A w hw _ _ hi]
  ring

omit [Fintype V] in
theorem fixHeight_apply (hw : w ∉ A) (y : V → ℝ) : height A hA a (fixHeight A hA a w y) = 0 := by
  unfold fixHeight
  rw [height_shift A w hA a hw,add_neg_cancel]

omit [Fintype V] in
theorem height_coord (hw : w ∉ A) (y : V → ℝ) (hy : height A hA a y = 0) :
    fixHeight A hA a w (fixCoord A a i w y) = y := by
  unfold fixHeight fixCoord
  rw [height_shift A w hA a hw,hy,zero_add,shift_cancel]

omit [Fintype V] in
theorem coord_height (hi : i ∈ A) (hw : w ∉ A) (y : V → ℝ) (hy : y i = a) :
    fixCoord A a i w (fixHeight A hA a w y) = y := by
  unfold fixCoord fixHeight
  rw [shift_active A w hw _ _ hi,hy,sub_add_cancel_left,shift_cancel]

def sectionSource (K : Tower.Complex V) : Set ↥(face K A hA a) :=
  {y | y.val.val ∈ active A w ∧ fixCoord A a i w y.val.val ∈ active A w}

def sectionTarget (K : Tower.Complex V) : Set ↥(cone K i w) :=
  {p | restore i w a p.val ∈ active A w ∧
       fixHeight A hA a w (restore i w a p.val) ∈ active A w}

theorem open_sectionSource : IsOpen (sectionSource A hA a i w K) := by
  have c : Continuous (fun y : ↥(face K A hA a) => y.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((isOpen_active A w).preimage c).inter
    ((isOpen_active A w).preimage ((continuous_fixCoord A a i w).comp c))

theorem open_sectionTarget : IsOpen (sectionTarget A hA a i w K) := by
  have c : Continuous (fun p : ↥(cone K i w) => restore i w a p.val) :=
    (continuous_restore i w a).comp continuous_subtype_val
  exact ((isOpen_active A w).preimage c).inter
    ((isOpen_active A w).preimage ((continuous_fixHeight A hA a w).comp c))

theorem mem_sectionSource (ha : 0 < a) (x : ↥(face K A hA a))
    (hx : ∀ j ∈ A, x.val.val j = a) (hi : i ∈ A) (hw : a < x.val.val w) :
    x ∈ sectionSource A hA a i w K := by
  have h := (mem_source K A hA a w ha x.val hx hw).1
  refine ⟨h,?_⟩
  unfold fixCoord
  rw [hx i hi,sub_self,shift_zero]
  exact h

theorem fixed_mem (y : ↥(sectionSource A hA a i w K)) :
    fixCoord A a i w y.val.val.val ∈ K.points :=
  mem_shift A w y.val.val _ y.property.1 y.property.2

theorem fixed_restore (hi : i ∈ A) (hw : w ∉ A) (y : ↥(sectionSource A hA a i w K)) :
    restore i w a (forget i w (fixCoord A a i w y.val.val.val)) = fixCoord A a i w y.val.val.val :=
  restore_forget i w a (fun e => hw (e ▸ hi)) _ (fixCoord_apply A a i w hi hw _)
    (K.total _ (fixed_mem A hA a i w y))

theorem restored_mem (hi : i ∈ A) (p : ↥(sectionTarget A hA a i w K)) :
    restore i w a p.val.val ∈ K.points :=
  restore_mem i w a p.val (p.property.1 i (Finset.mem_insert_of_mem hi))
    (p.property.1 w (Finset.mem_insert_self _ _))

theorem restored_coord (hi : i ∈ A) (hw : w ∉ A) (p : ↥(sectionTarget A hA a i w K)) :
    fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val)) = restore i w a p.val.val := by
  have ne : i ≠ w := fun e => hw (e ▸ hi)
  apply coord_height A hA a i w hi hw
  simp [restore,p.val.property.1,ne]

end SectionTransfer


section LinkModel

variable [DecidableEq V] (K : Tower.Complex V)
    (A : Finset V) (hA : A.Nonempty) (a : ℝ) (i w : V) (hi : i ∈ A) (hw : w ∉ A)

def toLink (hi : i ∈ A) (hw : w ∉ A) (y : ↥(sectionSource A hA a i w K)) :
    ↥(sectionTarget A hA a i w K) :=
  ⟨⟨forget i w (fixCoord A a i w y.val.val.val),forget_mem i w
    ⟨_,fixed_mem A hA a i w y⟩ (y.property.2 i (Finset.mem_insert_of_mem hi))
    (y.property.2 w (Finset.mem_insert_self _ _))⟩,by
      change restore i w a (forget i w (fixCoord A a i w y.val.val.val)) ∈ active A w ∧
        fixHeight A hA a w (restore i w a (forget i w (fixCoord A a i w y.val.val.val))) ∈ active A w
      rw [fixed_restore A hA a i w hi hw y,height_coord A hA a i w hw _ y.val.property]
      exact ⟨y.property.2,y.property.1⟩⟩

def fromLink (hi : i ∈ A) (hw : w ∉ A) (p : ↥(sectionTarget A hA a i w K)) :
    ↥(sectionSource A hA a i w K) :=
  ⟨⟨⟨fixHeight A hA a w (restore i w a p.val.val),
      mem_shift A w ⟨_,restored_mem A hA a i w hi p⟩ _ p.property.1 p.property.2⟩,
      fixHeight_apply A hA a w hw _⟩,by
    refine ⟨p.property.2,?_⟩
    change fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val)) ∈ active A w
    rw [restored_coord A hA a i w hi hw p]
    exact p.property.1⟩

def linkModel (hi : i ∈ A) (hw : w ∉ A) :
    ↥(sectionSource A hA a i w K) ≃ₜ ↥(sectionTarget A hA a i w K) where
  toFun := toLink K A hA a i w hi hw
  invFun := fromLink K A hA a i w hi hw
  left_inv y := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    change fixHeight A hA a w (restore i w a (forget i w (fixCoord A a i w y.val.val.val))) =
      y.val.val.val
    rw [fixed_restore A hA a i w hi hw y,height_coord A hA a i w hw _ y.val.property]
  right_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    change forget i w (fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val))) = p.val.val
    rw [restored_coord A hA a i w hi hw p,forget_restore i w a p.val]
  continuous_toFun := by
    have c : Continuous (fun y : ↥(sectionSource A hA a i w K) => y.val.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((continuous_forget i w).comp ((continuous_fixCoord A a i w).comp c)).subtype_mk
      _).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun p : ↥(sectionTarget A hA a i w K) => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((continuous_fixHeight A hA a w).comp ((continuous_restore i w a).comp c)).subtype_mk
      _).subtype_mk _).subtype_mk _

include hi hw in
theorem linkModel_support (y : ↥(sectionSource A hA a i w K)) :
    showsFace i w (linkModel K A hA a i w hi hw y).val.val y.val.val.val := by
  intro v
  exact (support_shift A w _ _ y.property.1 y.property.2 v).symm.trans
    (forget_shows i w _ (y.property.2 i (Finset.mem_insert_of_mem hi))
      (y.property.2 w (Finset.mem_insert_self _ _)) v)

end LinkModel

theorem section_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {D : Set Y} {U : Set X} {W : Set Y} {x : X}
    (op : IsOpen U) (hx : x ∈ U) (ow : IsOpen W) (e : ↥U ≃ₜ ↥W)
    (base : ∀ p : ↥U, p.val ∈ B ↔ (e p).val ∈ D)
    (h : SectionChart D (e ⟨x,hx⟩).val) : SectionChart B x := by
  letI : Nonempty ↥U := ⟨⟨x,hx⟩⟩
  letI : Nonempty ↥W := ⟨e ⟨x,hx⟩⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  let j := ow.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : W → Y)
  let f := (i.symm.trans e.toOpenPartialHomeomorph).trans j
  have mem : x ∈ i.symm.source := i.map_source (show (⟨x,hx⟩ : U) ∈ i.source from mem_univ _)
  have inv : i.symm x = ⟨x,hx⟩ := i.left_inv (show (⟨x,hx⟩ : U) ∈ i.source from mem_univ _)
  have src : x ∈ f.source := ⟨⟨mem,mem_univ _⟩,mem_univ _⟩
  have eq : f x = (e ⟨x,hx⟩).val := by
    change (e (i.symm x)).val = _
    rw [inv]
  have edge (p : X) (hp : p ∈ f.source) : p ∈ B ↔ f p ∈ D := by
    have val : (i.symm p).val = p := i.right_inv hp.1.1
    exact (iff_of_eq (congrArg (· ∈ B) val.symm)).trans (base _)
  rw [← eq] at h
  rcases h with ⟨c,hc,hd⟩|⟨c,hc,hd⟩
  · left
    refine ⟨f.trans c,⟨src,hc⟩,disjoint_left.mpr ?_⟩
    intro p hp hB
    exact disjoint_left.mp hd hp.2 ((edge p hp.1).mp hB)
  exact Or.inr ⟨f.trans c,⟨src,hc⟩,fun p hp => (edge p hp.1).trans (hd _ hp.2)⟩

/-- Edge links suffice for the transverse chart, regardless of how many
active truncating hyperplanes meet at the point. -/
theorem section_of_edges {D : Set ↥K.points} (H : EdgeCharts K D)
    (A : Finset V) (hA : A.Nonempty) {a : ℝ} (ha : 0 < a)
    (x : ↥(face K A hA a)) (hx : ∀ i ∈ A, x.val.val i = a)
    (w : V) (hw : a < x.val.val w) : SectionChart (Subtype.val ⁻¹' D) x := by
  classical
  obtain ⟨i,hi⟩ := id hA
  have hn : w ∉ A := fun he => hw.ne' (hx w he)
  have ne : i ≠ w := fun e => hn (e ▸ hi)
  refine section_transport (open_sectionSource A hA a i w)
    (mem_sectionSource A hA a i w ha x hx hi hw) (open_sectionTarget A hA a i w)
    (linkModel K A hA a i w hi hn) ?_ (H.edge i w ne _)
  intro y
  have h := linkModel_support K A hA a i w hi hn y
  refine ⟨fun hv => ⟨y.val.val,hv,h⟩,?_⟩
  rintro ⟨z,hz,he⟩
  exact (H.support _ _ (fun v => (he v).trans (h v).symm)).mp hz

end
end WeakSakuma.Frontier

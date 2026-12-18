module

public import StarGraph

/-!
# Local product at a truncated vertex star frontier

A direction common to the active coordinates, balanced by a larger coordinate,
makes the maximum of their excesses exactly the second product coordinate.
-/

@[expose] public section
namespace WeakSakuma.Frontier

open Set Topology
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}

def height (A : Finset V) (hA : A.Nonempty) (a : ℝ) (x : V → ℝ) : ℝ :=
  A.sup' hA (fun i => x i - a)

def face (K : Tower.Complex V) (A : Finset V) (hA : A.Nonempty) (a : ℝ) : Set ↥K.points :=
  {x | height A hA a x.val = 0}

def region (K : Tower.Complex V) (A : Finset V) (a : ℝ) : Set ↥K.points :=
  {y | ∃ i ∈ A, a ≤ y.val i}


section Height

variable (A : Finset V) (hA : A.Nonempty) (a : ℝ)

omit [Fintype V] in
theorem continuous_height : Continuous (height A hA a) :=
  Continuous.finset_sup'_apply (f := fun i (y : V → ℝ) => y i - a) hA
    (fun i _ => (continuous_apply i).sub continuous_const)

omit [Fintype V] in
theorem height_eq (y : V → ℝ) : ∃ i ∈ A, height A hA a y = y i - a :=
  Finset.exists_mem_eq_sup' hA _

omit [Fintype V] in
theorem le_height (y : V → ℝ) {i : V} (hi : i ∈ A) : y i - a ≤ height A hA a y :=
  Finset.le_sup' (fun j => y j - a) hi

omit [Fintype V] in
theorem height_zero (x : V → ℝ) (hx : ∀ i ∈ A, x i = a) : height A hA a x = 0 := by
  obtain ⟨i,hi,he⟩ := height_eq A hA a x
  rw [he, hx i hi, sub_self]

theorem mem_region (y : ↥K.points) : y ∈ region K A a ↔ 0 ≤ height A hA a y.val := by
  constructor
  · rintro ⟨i,hi,hy⟩
    exact (sub_nonneg.mpr hy).trans (le_height A hA a y.val hi)
  · intro hy
    obtain ⟨i,hi,he⟩ := height_eq A hA a y.val
    rw [he] at hy
    exact ⟨i,hi,sub_nonneg.mp hy⟩

end Height

section Shift

variable [DecidableEq V] (A : Finset V) (w : V)

def dir (i : V) : ℝ :=
  (if i ∈ A then (1 : ℝ) else 0) - (if i = w then (A.card : ℝ) else 0)

def shift (y : V → ℝ) (t : ℝ) (i : V) := y i + t * dir A w i

def active : Set (V → ℝ) := {y | ∀ i ∈ insert w A, 0 < y i}

theorem dir_sum : ∑ i, dir A w i = 0 := by
  simp [dir,Finset.sum_sub_distrib,Finset.sum_ite_mem]

omit [Fintype V] in
theorem shift_active (hw : w ∉ A) (y : V → ℝ) (t : ℝ) {i : V} (hi : i ∈ A) :
    shift A w y t i = y i + t := by
  have ne : i ≠ w := fun e => hw (e ▸ hi)
  simp [shift,dir,hi,ne]

omit [Fintype V] in
theorem shift_inactive (y : V → ℝ) (t : ℝ) {i : V} (hi : i ∉ insert w A) :
    shift A w y t i = y i := by
  simp only [Finset.mem_insert,not_or] at hi
  simp [shift,dir,hi.1,hi.2]

omit [Fintype V] in
theorem shift_zero (y : V → ℝ) : shift A w y 0 = y := by
  ext i
  simp [shift]

omit [Fintype V] in
theorem shift_cancel (y : V → ℝ) (t : ℝ) : shift A w (shift A w y t) (-t) = y := by
  ext i
  simp [shift]

omit [Fintype V] in
theorem shift_undo (y : V → ℝ) (t : ℝ) : shift A w (shift A w y (-t)) t = y := by
  simpa only [neg_neg] using shift_cancel A w y (-t)

omit [Fintype V] in
theorem height_shift (hA : A.Nonempty) (a : ℝ) (hw : w ∉ A) (y : V → ℝ) (t : ℝ) :
    height A hA a (shift A w y t) = height A hA a y + t := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := height_eq A hA a (shift A w y t)
    rw [he,shift_active A w hw y t hi]
    linarith [le_height A hA a y hi]
  · obtain ⟨i,hi,he⟩ := height_eq A hA a y
    have e := le_height A hA a (shift A w y t) hi
    rw [shift_active A w hw y t hi] at e
    linarith

omit [Fintype V] in
theorem continuous_shift {X : Type*} [TopologicalSpace X] {y : X → V → ℝ} {t : X → ℝ}
    (cy : Continuous y) (ct : Continuous t) :
    Continuous fun x => shift A w (y x) (t x) :=
  continuous_pi fun i => ((continuous_apply i).comp cy).add (ct.mul continuous_const)

omit [Fintype V] in
theorem isOpen_active : IsOpen (active A w) := by
  have he : active A w = ⋂ i ∈ insert w A, {y : V → ℝ | 0 < y i} := by
    ext x
    simp [active]
  rw [he]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)

omit [Fintype V] in
theorem support_shift (y : V → ℝ) (t : ℝ) (hy : y ∈ active A w)
    (ht : shift A w y t ∈ active A w) (i : V) : shift A w y t i = 0 ↔ y i = 0 := by
  by_cases hi : i ∈ insert w A
  · exact iff_of_false (ht i hi).ne' (hy i hi).ne'
  rw [shift_inactive A w y t hi]

theorem mem_shift (y : ↥K.points) (t : ℝ) (hy : y.val ∈ active A w)
    (ht : shift A w y.val t ∈ active A w) : shift A w y.val t ∈ K.points := by
  refine K.face _ y.property _ ?_ ?_ fun i => (support_shift A w _ _ hy ht i).mpr
  · intro i
    by_cases hi : i ∈ insert w A
    · exact (ht i hi).le
    rw [shift_inactive A w _ _ hi]
    exact K.nonneg _ y.property i
  · simp only [shift,Finset.sum_add_distrib,← Finset.mul_sum,K.total _ y.property,
      dir_sum,mul_zero,add_zero]

end Shift


section Product

variable [DecidableEq V] (K : Tower.Complex V) (A : Finset V) (hA : A.Nonempty) (a : ℝ) (w : V)

def source : Set ↥K.points := {y | y.val ∈ active A w ∧
  shift A w y.val (-height A hA a y.val) ∈ active A w}

def target : Set (↥(face K A hA a) × ℝ) := {p | p.1.val.val ∈ active A w ∧
  shift A w p.1.val.val p.2 ∈ active A w}

theorem open_source : IsOpen (source K A hA a w) :=
  ((isOpen_active A w).preimage continuous_subtype_val).inter
    ((isOpen_active A w).preimage (continuous_shift A w continuous_subtype_val
      ((continuous_height A hA a).comp continuous_subtype_val).neg))

theorem open_target : IsOpen (target K A hA a w) := by
  have cy : Continuous (fun p : ↥(face K A hA a) × ℝ => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  exact ((isOpen_active A w).preimage cy).inter
    ((isOpen_active A w).preimage (continuous_shift A w cy continuous_snd))

theorem mem_source (ha : 0 < a) (x : ↥K.points) (hx : ∀ i ∈ A, x.val i = a)
    (hw : a < x.val w) : x ∈ source K A hA a w := by
  have h : x.val ∈ active A w := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha.trans hw
    · exact ha.trans_eq (hx i hi).symm
  refine ⟨h,?_⟩
  rw [height_zero A hA a _ hx,neg_zero,shift_zero]
  exact h

def forward (hw : w ∉ A) (y : ↥(source K A hA a w)) : ↥(target K A hA a w) :=
  ⟨(⟨⟨shift A w y.val.val (-height A hA a y.val.val),
         mem_shift A w y.val _ y.property.1 y.property.2⟩,by
      change height A hA a (shift A w y.val.val _) = 0
      rw [height_shift A w hA a hw,add_neg_cancel]⟩,
    height A hA a y.val.val), by
      refine ⟨y.property.2,?_⟩
      change shift A w (shift A w y.val.val (-height A hA a y.val.val))
        (height A hA a y.val.val) ∈ active A w
      rw [shift_undo]
      exact y.property.1⟩

def backward (hw : w ∉ A) (p : ↥(target K A hA a w)) : ↥(source K A hA a w) :=
  ⟨⟨shift A w p.val.1.val.val p.val.2,mem_shift A w p.val.1.val _ p.property.1 p.property.2⟩,by
    refine ⟨p.property.2,?_⟩
    change shift A w (shift A w p.val.1.val.val p.val.2)
      (-height A hA a (shift A w p.val.1.val.val p.val.2)) ∈ active A w
    have hp : height A hA a p.val.1.val.val = 0 := p.val.1.property
    rw [height_shift A w hA a hw,hp,zero_add,shift_cancel]
    exact p.property.1⟩

def product (hw : w ∉ A) : ↥(source K A hA a w) ≃ₜ ↥(target K A hA a w) where
  toFun := forward K A hA a w hw
  invFun := backward K A hA a w hw
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact shift_undo A w y.val.val (height A hA a y.val.val)
  right_inv p := by
    have hp : height A hA a p.val.1.val.val = 0 := p.val.1.property
    have ht : height A hA a (shift A w p.val.1.val.val p.val.2) = p.val.2 := by
      rw [height_shift A w hA a hw,hp,zero_add]
    apply Subtype.ext
    refine Prod.ext ?_ ht
    apply Subtype.ext
    apply Subtype.ext
    change shift A w (shift A w p.val.1.val.val p.val.2)
      (-height A hA a (shift A w p.val.1.val.val p.val.2)) = p.val.1.val.val
    rw [ht,shift_cancel]
  continuous_toFun := by
    have cy : Continuous (fun y : ↥(source K A hA a w) => y.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have ct := (continuous_height A hA a).comp cy
    exact ((((continuous_shift A w cy ct.neg).subtype_mk _).subtype_mk _).prodMk ct).subtype_mk _
  continuous_invFun := by
    have cy : Continuous (fun p : ↥(target K A hA a w) => p.val.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val.fst)
    exact ((continuous_shift A w cy continuous_subtype_val.snd).subtype_mk _).subtype_mk _

end Product


/-- The local frontier has a signed product coordinate. The first projection
preserves the support, so it also preserves every union of simplicial faces. -/
theorem chart (A : Finset V) (hA : A.Nonempty) {a : ℝ} (ha : 0 < a)
    (x : ↥K.points) (hx : ∀ i ∈ A, x.val i = a) (w : V) (hw : a < x.val w) :
    ∃ U : Set ↥K.points, IsOpen U ∧ x ∈ U ∧
    ∃ W : Set (↥(face K A hA a) × ℝ), IsOpen W ∧
    ∃ e : ↥U ≃ₜ ↥W,
      (∀ p, (e p).val.2 = height A hA a p.val.val) ∧
      (∀ p, p.val ∈ region K A a ↔ 0 ≤ (e p).val.2) ∧
      (∀ p i, (e p).val.1.val.val i = 0 ↔ p.val.val i = 0) ∧
      (∀ p, p.val = x → (e p).val.1.val = x ∧ (e p).val.2 = 0) := by
  classical
  have hn : w ∉ A := fun hu => hw.ne' (hx w hu)
  refine ⟨source K A hA a w,open_source K A hA a w,mem_source K A hA a w ha x hx hw,
    target K A hA a w,open_target K A hA a w,product K A hA a w hn,fun _ => rfl,
    fun p => mem_region A hA a p.val,fun p => support_shift A w _ _ p.property.1 p.property.2,
    ?_⟩
  intro p hp
  have ht : height A hA a p.val.val = 0 := by
    rw [hp]
    exact height_zero A hA a x.val hx
  refine ⟨Subtype.ext ?_,ht⟩
  change shift A w p.val.val (-height A hA a p.val.val) = x.val
  rw [ht,neg_zero,shift_zero,hp]

end
end WeakSakuma.Frontier

module
public import GeneralPosition
public import StarGraph

/-!
# Stability of embeddings in a common system of affine coordinates

When two distinct points have equal images, remove the common mass in
their barycentric coordinates and rescale. This produces two points in
disjoint faces with equal projected images. The straight paths to the
new points still have equal projected images, hence their lifts from
the original collision agree throughout. The remaining pairs form a
compact set independent of the vertex positions.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function StarGraph
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} [TopologicalSpace X] [T2Space X]

def affine (p : V → R3) (x : ↥K.points) := ∑ i, x.val i • p i

def separated (K : Tower.Complex V) : Set (↥K.points × ↥K.points) :=
  {z | ∀ i, z.1.val i = 0 ∨ z.2.val i = 0}

theorem compact_separated (K : Tower.Complex V) : IsCompact (separated K) := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  have h : separated K = ⋂ i, {z : ↥K.points × ↥K.points | z.1.val i = 0} ∪
      {z | z.2.val i = 0} := by ext z; simp [separated]
  rw [h]
  apply IsClosed.isCompact
  refine isClosed_iInter fun i => ?_
  exact (isClosed_eq ((continuous_apply i).comp continuous_fst.subtype_val) continuous_const).union
    (isClosed_eq ((continuous_apply i).comp continuous_snd.subtype_val) continuous_const)

theorem separated_ne {x y : ↥K.points} (h : (x,y) ∈ separated K) : x ≠ y := by
  rintro rfl
  have zero (i) : x.val i = 0 := (h i).elim id id
  have one := K.total _ x.property
  simp [zero] at one

theorem common_lt {x y : ↥K.points} (hne : x ≠ y) : shared x y < 1 := by
  have le := shared_le x y
  by_contra! h
  have eq := le.antisymm h
  have same (u : ↥K.points) (a : ∀ i, min (x.val i) (y.val i) ≤ u.val i) (i : V) :
      min (x.val i) (y.val i) = u.val i := by
    apply (a i).eq_of_not_lt
    intro lt
    have s := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => a j) ⟨i,Finset.mem_univ _,lt⟩
    exact s.ne (eq.trans (K.total _ u.property).symm)
  exact hne (Subtype.ext (funext fun i =>
    (same x (fun _ => min_le_left _ _) i).symm.trans (same y (fun _ => min_le_right _ _) i)))

def trim (x : ↥K.points) (b : V → ℝ) (b0 : ∀ i, 0 ≤ b i) (le : ∀ i, b i ≤ x.val i)
    (h : ∑ i, b i < 1) : ↥K.points :=
  ⟨fun i => (x.val i-b i)/(1-∑ i, b i),by
    apply K.face _ x.property
    · exact fun i => div_nonneg (sub_nonneg.mpr (le i)) (sub_nonneg.mpr h.le)
    · simp only [div_eq_mul_inv,← Finset.sum_mul]
      rw [← div_eq_mul_inv,Finset.sum_sub_distrib,K.total _ x.property,
        div_self (sub_pos.mpr h).ne']
    intro i hi
    have z := (le i).trans_eq hi
    simp [hi,z.antisymm (b0 i)]⟩

theorem trim_support {x : ↥K.points} {b : V → ℝ} (b0 : ∀ i, 0 ≤ b i)
    (le : ∀ i, b i ≤ x.val i) (h : ∑ i, b i < 1) (i : V) (hi : x.val i = 0) :
    (trim x b b0 le h).val i = 0 := by
  have z := (le i).trans_eq hi
  simp [trim,hi,z.antisymm (b0 i)]

theorem trim_affine {x : ↥K.points} {b : V → ℝ} (b0 : ∀ i, 0 ≤ b i)
    (le : ∀ i, b i ≤ x.val i) (h : ∑ i, b i < 1) (p : V → R3) :
    affine p (trim x b b0 le h) =
    (1-∑ i, b i)⁻¹ • (affine p x - ∑ i, b i • p i) := by
  simp only [affine,trim,div_eq_inv_mul,mul_smul,sub_smul,Finset.smul_sum,
    smul_sub,Finset.sum_sub_distrib]

theorem affine_line (p : V → R3) (x y : ↥K.points) (s : ∀ i, x.val i = 0 → y.val i = 0)
    (t : I) : affine p (line x y s t) = (1-t.val) • affine p x + t.val • affine p y := by
  simp only [affine,line,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

theorem local_unique {q : X → R3} (loc : IsLocallyInjective q) {a b : I → X}
    (ca : Continuous a) (cb : Continuous b) (eq : ∀ t, q (a t) = q (b t))
    (start : a 0 = b 0) : a 1 = b 1 := by
  let S := {t | a t = b t}
  have op : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro t ht
    obtain ⟨U,hU,u,inj⟩ := loc (a t)
    have e : a t = b t := ht
    exact ⟨a ⁻¹' U ∩ b ⁻¹' U,fun s h => inj h.1 h.2 (eq s),
      (hU.preimage ca).inter (hU.preimage cb),u,show b t ∈ U from e ▸ u⟩
  have s := IsClopen.eq_univ (s := S) ⟨isClosed_eq ca cb,op⟩ ⟨0,start⟩
  exact show (1:I) ∈ S from s.symm ▸ mem_univ _

theorem injective_of_separated {q : X → R3} (loc : IsLocallyInjective q)
    {u : ↥K.points → X} (cu : Continuous u) {p : V → R3}
    (aff : ∀ x, q (u x) = affine p x)
    (dis : ∀ z ∈ separated K, u z.1 ≠ u z.2) : Injective u := by
  intro x y eq
  by_contra ne
  let b := fun i => min (x.val i) (y.val i)
  have b0 : ∀ i, 0 ≤ b i := fun i => le_min (K.nonneg _ x.property i) (K.nonneg _ y.property i)
  have bx : ∀ i, b i ≤ x.val i := fun i => min_le_left _ _
  have by' : ∀ i, b i ≤ y.val i := fun i => min_le_right _ _
  have h : ∑ i, b i < 1 := common_lt ne
  let x' := trim x b b0 bx h
  let y' := trim y b b0 by' h
  have apart : (x',y') ∈ separated K := by
    intro i
    rcases le_total (x.val i) (y.val i) with l|l
    · left; simp [x',trim,b,min_eq_left l]
    right; simp [y',trim,b,min_eq_right l]
  have eq₁ : affine p x = affine p y := (aff _).symm.trans ((congrArg q eq).trans (aff _))
  have eq₂ : affine p x' = affine p y' := by
    unfold x' y'
    rw [trim_affine,trim_affine,eq₁]
  have sx := trim_support b0 bx h
  have sy := trim_support b0 by' h
  have cx : Continuous (fun t => u (line x x' sx t)) :=
    cu.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => sx))
  have cy : Continuous (fun t => u (line y y' sy t)) :=
    cu.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => sy))
  have same := local_unique loc cx cy (by
    intro t
    rw [aff,aff,affine_line,affine_line,eq₁,eq₂]) (by simpa)
  exact dis _ apart (by simpa only [line_one] using same)

end
end WeakSakuma.Position
end

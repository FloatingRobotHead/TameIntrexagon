module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval

@[expose] public section

section
/-! ## Annulus -/

/-!
# From a proper exterior disk to a disk spanning the core

The closed tube is the product of the parameter circle and a closed
square, using the maximum norm on ℝ × ℝ. Its radial annulus meets the
exterior disk only along their common boundary curve. Concatenating in
the radial parameter gives a map of the cylinder which identifies exactly
the points on its last circle. It therefore embeds the cone on the circle.
-/

namespace WeakSakuma
open Set Topology
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {X : Type*} [TopologicalSpace X]

/-- A parametrized disk, with the boundary at height zero and the
center represented by the collapsed circle at height one. -/
def IsSpanningDisk (C : 𝕋₁ → X) (D : 𝕋₁ × I → X) : Prop :=
  Continuous D ∧ (∀ s, D (s,0) = C s) ∧
    ∀ p q, D p = D q ↔ p = q ∨ p.2 = 1 ∧ q.2 = 1

def capSetoid : Setoid (𝕋₁ × I) where
  r p q := p = q ∨ p.2 = 1 ∧ q.2 = 1
  iseqv := by
    constructor
    · intro p
      exact Or.inl rfl
    · rintro p q (e | ⟨hp,hq⟩)
      · exact Or.inl e.symm
      · exact Or.inr ⟨hq,hp⟩
    · rintro p q r (rfl | ⟨hp,hq⟩) h
      · exact h
      rcases h with rfl | ⟨_,hr⟩
      · exact Or.inr ⟨hp,hq⟩
      · exact Or.inr ⟨hp,hr⟩

abbrev ConeDisk := Quotient capSetoid

theorem IsSpanningDisk.embedding [T2Space X] {C : 𝕋₁ → X} {D : 𝕋₁ × I → X}
    (hd : IsSpanningDisk C D) :
    ∃ f : ConeDisk → X, IsClosedEmbedding f ∧ ∀ p, f (Quotient.mk capSetoid p) = D p := by
  have well : ∀ p q, capSetoid.r p q → D p = D q := fun p q => (hd.2.2 p q).mpr
  let f : ConeDisk → X := Quotient.lift D well
  have cf : Continuous f := continuous_quot_lift well hd.1
  refine ⟨f,cf.isClosedEmbedding ?_,fun _ => rfl⟩
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b h
  exact Quotient.sound ((hd.2.2 a b).mp h)

/-- Closed product neighborhood of the core in tube coordinates. -/
def tubeBlock : Set (𝕋₁ × (ℝ × ℝ)) := univ ×ˢ Metric.closedBall (0 : ℝ × ℝ) 1

def annulus (F : 𝕋₁ × (ℝ × ℝ) → X) (b : 𝕋₁ → ℝ × ℝ) (m : ℤ) (p : 𝕋₁ × I) :=
  F (p.1,p.2.val • b (m • p.1))

theorem radial_norm (b : 𝕋₁ → ℝ × ℝ) (hb : ∀ s, ‖b s‖ = 1)
    (m : ℤ) (p : 𝕋₁ × I) : ‖p.2.val • b (m • p.1)‖ = p.2.val := by
  rw [norm_smul_of_nonneg p.2.property.1,hb,mul_one]

theorem radial_mem (b : 𝕋₁ → ℝ × ℝ) (hb : ∀ s, ‖b s‖ = 1)
    (m : ℤ) (p : 𝕋₁ × I) : (p.1,p.2.val • b (m • p.1)) ∈ tubeBlock := by
  refine ⟨mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,radial_norm b hb m p]
  exact p.2.property.2

theorem annulus_embedding [T2Space X] (F : 𝕋₁ × (ℝ × ℝ) → X)
    (b : 𝕋₁ → ℝ × ℝ) (m : ℤ)
    (cf : ContinuousOn F tubeBlock) (inj : InjOn F tubeBlock)
    (cb : Continuous b) (hb : ∀ s, ‖b s‖ = 1) :
    IsClosedEmbedding (annulus F b m) := by
  have c : Continuous (annulus F b m) := cf.comp_continuous
    (continuous_fst.prodMk (continuous_snd.subtype_val.smul
      (cb.comp (continuous_fst.zsmul m)))) (radial_mem b hb m)
  apply c.isClosedEmbedding
  intro p q eq
  have same := inj (radial_mem b hb m p) (radial_mem b hb m q) eq
  refine Prod.ext (congrArg (fun z : 𝕋₁ × (ℝ × ℝ) => z.1) same) (Subtype.ext ?_)
  rw [← radial_norm b hb m p,← radial_norm b hb m q]
  exact congrArg (fun z : 𝕋₁ × (ℝ × ℝ) => ‖z.2‖) same

omit [TopologicalSpace X] in
@[simp] theorem annulus_core (F : 𝕋₁ × (ℝ × ℝ) → X) (b : 𝕋₁ → ℝ × ℝ)
    (m : ℤ) (s : 𝕋₁) : annulus F b m (s,0) = F (s,0) := by simp [annulus]

omit [TopologicalSpace X] in
@[simp] theorem annulus_slope (F : 𝕋₁ × (ℝ × ℝ) → X) (b : 𝕋₁ → ℝ × ℝ)
    (m : ℤ) (s : 𝕋₁) : annulus F b m (s,1) = F (s,b (m • s)) := by simp [annulus]

/-- Glue an annulus to a disk along the annulus's last circle.
Disjointness is needed only for positive disk heights. -/
theorem glue_annulus {A D : 𝕋₁ × I → X}
    (ha : IsEmbedding A) (hd : IsSpanningDisk (fun s => A (s,1)) D)
    (out : ∀ s (r : I), r ≠ 0 → D (s,r) ∉ range A) :
    ∃ E, IsSpanningDisk (fun s => A (s,0)) E ∧ range E = range A ∪ range D := by
  let P (s : 𝕋₁) : Path (A (s,0)) (A (s,1)) :=
    ⟨⟨fun r => A (s,r),ha.continuous.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
  let Q (s : 𝕋₁) : Path (A (s,1)) (D (s,1)) :=
    ⟨⟨fun r => D (s,r),hd.1.comp (continuous_const.prodMk continuous_id)⟩,hd.2.1 s,rfl⟩
  let E (p : 𝕋₁ × I) := ((P p.1).trans (Q p.1)) p.2
  have ce : Continuous E := Path.trans_continuous_family P ha.continuous Q hd.1
  have part (p : 𝕋₁ × I) :
      (∃ r : I, r.val = 2*p.2.val ∧ E p = A (p.1,r)) ∨
      (∃ r : I, r.val = 2*p.2.val - 1 ∧ r ≠ 0 ∧ E p = D (p.1,r)) := by
    unfold E
    rw [Path.trans_apply]
    split_ifs with h
    · exact Or.inl ⟨_,rfl,rfl⟩
    refine Or.inr ⟨_,rfl,?_,rfl⟩
    intro eq
    have bad : 2*p.2.val - 1 = 0 := congrArg Subtype.val eq
    linarith
  refine ⟨E,⟨ce,fun s => ((P s).trans (Q s)).source,?_⟩,?_⟩
  · intro p q
    constructor
    · intro eq
      rcases part p with ⟨r,hr,er⟩ | ⟨r,hr,nr,er⟩ <;>
        rcases part q with ⟨t,ht,et⟩ | ⟨t,ht,nt,et⟩ <;> rw [er,et] at eq
      · obtain ⟨a,b⟩ := Prod.mk.inj (ha.injective eq)
        subst t
        exact Or.inl (Prod.ext a (Subtype.ext (by linarith)))
      · exact (out _ _ nt ⟨_,eq⟩).elim
      · exact (out _ _ nr ⟨_,eq.symm⟩).elim
      rcases (hd.2.2 _ _).mp eq with same | ⟨a,b⟩
      · obtain ⟨a,b⟩ := Prod.mk.inj same
        subst t
        exact Or.inl (Prod.ext a (Subtype.ext (by linarith)))
      have ar : r.val = 1 := congrArg Subtype.val (show r = 1 from a)
      have bt : t.val = 1 := congrArg Subtype.val (show t = 1 from b)
      right
      constructor <;> apply Subtype.ext <;> change _ = (1:ℝ) <;> linarith
    rintro (rfl | ⟨hp,hq⟩)
    · rfl
    unfold E
    rw [hp,hq,Path.target,Path.target]
    exact (hd.2.2 _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    rcases part p with ⟨r,_,eq⟩ | ⟨r,_,_,eq⟩
    · exact Or.inl ⟨_,eq.symm⟩
    · exact Or.inr ⟨_,eq.symm⟩
  have cover (s : 𝕋₁) (h : z ∈ range (P s) ∪ range (Q s)) : z ∈ range E := by
    rw [← Path.trans_range] at h
    obtain ⟨r,hr⟩ := h
    exact ⟨(s,r),hr⟩
  rintro (⟨⟨s,r⟩,h⟩ | ⟨⟨s,r⟩,h⟩)
  · exact cover s (Or.inl ⟨r,h⟩)
  · exact cover s (Or.inr ⟨r,h⟩)

/-- A proper exterior disk spanning the slope yields an embedded disk
spanning the core. The resulting disk consists precisely of the two pieces. -/
theorem core_disk [T2Space X] (F : 𝕋₁ × (ℝ × ℝ) → X)
    (b : 𝕋₁ → ℝ × ℝ) (m : ℤ)
    (cf : ContinuousOn F tubeBlock) (inj : InjOn F tubeBlock)
    (cb : Continuous b) (hb : ∀ s, ‖b s‖ = 1)
    {D : 𝕋₁ × I → X} (hd : IsSpanningDisk (fun s => F (s,b (m • s))) D)
    (out : ∀ s (r : I), r ≠ 0 → D (s,r) ∉ F '' tubeBlock) :
    ∃ E, IsSpanningDisk (fun s => F (s,0)) E ∧ range E = range (annulus F b m) ∪ range D := by
  have ha := annulus_embedding F b m cf inj cb hb
  have disk : IsSpanningDisk (fun s => annulus F b m (s,1)) D := by
    simp only [annulus_slope]
    exact hd
  have disjoint (s : 𝕋₁) (r : I) (hr : r ≠ 0) : D (s,r) ∉ range (annulus F b m) := by
    rintro ⟨p,hp⟩
    exact out s r hr ⟨_,radial_mem b hb m p,hp⟩
  simpa only [annulus_core] using glue_annulus ha.isEmbedding disk disjoint

end
end WeakSakuma

end

section
/-! ## Approx -/

/-!
# Finite triangular approximation of a parametrized disk

Use the square with its vertical sides identified and the top edge collapsed.
Each mesh square is cut along its rising diagonal. The floor convention
chooses one formula at shared edges. The formulas agree there, so the
resulting interpolant is continuous on the whole square.
-/
namespace WeakSakuma.Approx
open Set
open scoped unitInterval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Values at bottom left, bottom right, top left and top right. -/
def tri (a b c d : E) (x y : ℝ) : E :=
  if x ≤ y then (1-y) • a + (y-x) • c + x • d
  else (1-x) • a + (x-y) • b + y • d

theorem tri_cont {B : Type*} [TopologicalSpace B] (a b c d : E)
    {x y : B → ℝ} (cx : Continuous x) (cy : Continuous y) :
    Continuous (fun p => tri a b c d (x p) (y p)) := by
  unfold tri
  refine Continuous.if_le ?_ ?_ cx cy ?_
  · exact (((continuous_const.sub cy).smul continuous_const).add
      ((cy.sub cx).smul continuous_const)).add (cx.smul continuous_const)
  · exact (((continuous_const.sub cx).smul continuous_const).add
      ((cx.sub cy).smul continuous_const)).add (cy.smul continuous_const)
  · intro p eq
    simp [eq]

theorem tri_left (a b c d : E) {y : ℝ} (h : 0 ≤ y) :
    tri a b c d 0 y = (1-y) • a + y • c := by simp [tri,h]

theorem tri_top (a b c d : E) {x : ℝ} (h : x ≤ 1) :
    tri a b c d x 1 = (1-x) • c + x • d := by simp [tri,h]

theorem tri_bottom (a b c d : E) {x : ℝ} (h : 0 ≤ x) :
    tri a b c d x 0 = (1-x) • a + x • b := by
  rcases h.eq_or_lt with h|h
  · simp [tri,←h]
  simp [tri,not_le.mpr h]

theorem tri_right (a b c d : E) {y : ℝ} (h : y ≤ 1) :
    tri a b c d 1 y = (1-y) • b + y • d := by
  rcases h.eq_or_lt with h|h
  · simp [tri,h]
  simp [tri,not_le.mpr h]

def index (N : ℕ) (x : I) := ⌊x.val * (N:ℝ)⌋₊
def localCoord (N i : ℕ) (x : I) := x.val * (N:ℝ) - i
def node (N i : ℕ) : I :=
  ⟨min 1 ((i:ℝ) / N), le_min zero_le_one
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩

theorem node_zero (N : ℕ) : node N 0 = 0 := by
  apply Subtype.ext
  change min 1 ((0:ℕ) / (N:ℝ)) = (0:ℝ)
  simp

theorem node_end {N : ℕ} (hn : 0 < N) : node N N = 1 := by
  apply Subtype.ext
  change min 1 ((N:ℝ) / N) = (1:ℝ)
  rw [div_self (Nat.cast_pos.mpr hn).ne',min_self]

theorem index_le (N : ℕ) (x : I) : index N x ≤ N :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) x.property.2)

theorem coord_bounds (N : ℕ) (x : I) : localCoord N (index N x) x ∈ Icc (0:ℝ) 1 := by
  have h := Nat.floor_le (mul_nonneg x.property.1 (Nat.cast_nonneg N))
  have g := Nat.lt_floor_add_one (x.val * (N:ℝ))
  unfold localCoord index
  exact ⟨sub_nonneg.mpr h,by linarith⟩

theorem at_cell {N i : ℕ} {x : I} (h : localCoord N i x ∈ Icc (0:ℝ) 1) :
    index N x = i ∨ (index N x = i+1 ∧ localCoord N i x = 1 ∧
      localCoord N (i+1) x = 0) := by
  obtain ⟨l,u⟩ := h
  rcases u.eq_or_lt with e|lt
  · unfold localCoord at *
    have eq : x.val * (N:ℝ) = ((i+1:ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_one]; linarith
    exact Or.inr ⟨by rw [index,eq,Nat.floor_natCast],e,sub_eq_zero.mpr eq⟩
  left
  exact (Nat.floor_eq_iff (mul_nonneg x.property.1 (Nat.cast_nonneg N))).mpr
    ⟨sub_nonneg.mp l, by unfold localCoord at lt; linarith⟩

def value (H : I × I → E) (N i j : ℕ) := H (node N i,node N j)

def piece (H : I × I → E) (N i j : ℕ) (p : I × I) :=
  tri (value H N i j) (value H N (i+1) j)
    (value H N i (j+1)) (value H N (i+1) (j+1))
    (localCoord N i p.1) (localCoord N j p.2)

def interp (H : I × I → E) (N : ℕ) (p : I × I) :=
  piece H N (index N p.1) (index N p.2) p

theorem piece_agrees (H : I × I → E) (N i j : ℕ) (p : I × I)
    (hi : localCoord N i p.1 ∈ Icc (0:ℝ) 1) (hj : localCoord N j p.2 ∈ Icc (0:ℝ) 1) :
    interp H N p = piece H N i j p := by
  unfold interp
  trans piece H N i (index N p.2) p
  · rcases at_cell hi with e|⟨e,t,u⟩
    · rw [e]
    have h := coord_bounds N p.2
    rw [e]
    unfold piece
    rw [u,t,tri_left _ _ _ _ h.1,tri_right _ _ _ _ h.2]
  rcases at_cell hj with e|⟨e,t,u⟩
  · rw [e]
  rw [e]
  unfold piece
  rw [u,t,tri_bottom _ _ _ _ hi.1,tri_top _ _ _ _ hi.2]

theorem interp_cont (H : I × I → E) (N : ℕ) : Continuous (interp H N) := by
  let C (k : ℕ × ℕ) : Set (I × I) :=
    {p | localCoord N k.1 p.1 ∈ Icc (0:ℝ) 1 ∧ localCoord N k.2 p.2 ∈ Icc (0:ℝ) 1}
  have co (i : ℕ) : Continuous (localCoord N i) :=
    (continuous_subtype_val.mul continuous_const).sub continuous_const
  have cl (k) : IsClosed (C k) :=
    (isClosed_Icc.preimage ((co k.1).comp continuous_fst)).inter
      (isClosed_Icc.preimage ((co k.2).comp continuous_snd))
  have cc (k) : ContinuousOn (interp H N) (C k) := by
    have cp : Continuous (piece H N k.1 k.2) :=
      tri_cont _ _ _ _ ((co k.1).comp continuous_fst) ((co k.2).comp continuous_snd)
    exact cp.continuousOn.congr (fun p hp => piece_agrees H N _ _ p hp.1 hp.2)
  have finite (S : Set (ℕ × ℕ)) (hs : S.Finite) :
      IsClosed (⋃ k ∈ S, C k) ∧ ContinuousOn (interp H N) (⋃ k ∈ S, C k) := by
    induction S, hs using Set.Finite.induction_on with
    | empty => simp
    | @insert k s _ _ ih =>
      rw [biUnion_insert]
      exact ⟨(cl k).union ih.1,(cc k).union_of_isClosed ih.2 (cl k) ih.1⟩
  let S := Iic N ×ˢ Iic N
  have cover : (⋃ k ∈ S, C k) = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion₂.mpr ⟨(index N p.1,index N p.2),⟨index_le N _,index_le N _⟩,
      coord_bounds N _,coord_bounds N _⟩
  apply continuousOn_univ.mp
  rw [← cover]
  exact (finite S ((finite_Iic N).prod (finite_Iic N))).2

theorem interp_seam (H : I × I → E) {N : ℕ} (hn : 0 < N)
    (seam : ∀ t, H (0,t) = H (1,t)) (t : I) :
    interp H N (0,t) = interp H N (1,t) := by
  have i0 : index N 0 = 0 := by simp [index]
  have i1 : index N 1 = N := by simp [index]
  have c0 : localCoord N 0 0 = 0 := by simp [localCoord]
  have c1 : localCoord N N 1 = 0 := by simp [localCoord]
  simp only [interp,piece,i0,i1,c0,c1,tri_left _ _ _ _ (coord_bounds N t).1,value,
    node_zero,node_end hn,seam]

theorem interp_center (H : I × I → E) {N : ℕ} (hn : 0 < N)
    (center : ∀ s, H (s,1) = H (0,1)) (s : I) :
    interp H N (s,1) = H (0,1) := by
  have i1 : index N 1 = N := by simp [index]
  have c1 : localCoord N N 1 = 0 := by simp [localCoord]
  simp only [interp,piece,i1,c1,tri_bottom _ _ _ _ (coord_bounds N s).1,value,node_end hn,center]
  rw [←add_smul,sub_add_cancel,one_smul]

theorem node_dist {N : ℕ} (hn : 0 < N) (x : I) {j : ℕ}
    (hj : j = index N x ∨ j = index N x + 1) :
    dist (node N j) x ≤ 1 / (N:ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  obtain ⟨l,u⟩ := coord_bounds N x
  unfold localCoord at l u
  have n : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have lo : x.val - 1/(N:ℝ) ≤ (j:ℝ)/N := by
    rw [le_div_iff₀ n, sub_mul,div_mul_cancel₀ _ n.ne']
    rcases hj with rfl|rfl
    · linarith
    · rw [Nat.cast_add, Nat.cast_one]; linarith
  have hi : (j:ℝ)/N ≤ x.val + 1/(N:ℝ) := by
    rw [div_le_iff₀ n, add_mul,div_mul_cancel₀ _ n.ne']
    rcases hj with rfl|rfl
    · linarith
    · rw [Nat.cast_add, Nat.cast_one]; linarith
  have le1 : x.val - 1/(N:ℝ) ≤ 1 :=
    (sub_le_self _ (div_nonneg zero_le_one n.le)).trans x.property.2
  have lb : x.val - 1/(N:ℝ) ≤ (node N j).val := le_min le1 lo
  have ub : (node N j).val ≤ x.val + 1/(N:ℝ) := (min_le_right _ _).trans hi
  constructor <;> linarith

theorem tri_bary {P : E → Prop} {a b c d : E} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ e, P e ∧ ∃ f, P f ∧ ∃ g, P g ∧ ∃ u v w : ℝ,
      0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ tri a b c d x y = u • e + v • f + w • g := by
  by_cases h : x ≤ y
  · exact ⟨a,ha,c,hc,d,hd,1-y,y-x,x,sub_nonneg.mpr hy.2,sub_nonneg.mpr h,hx.1,
      by linarith,if_pos h⟩
  exact ⟨a,ha,b,hb,d,hd,1-x,x-y,y,sub_nonneg.mpr hx.2,sub_nonneg.mpr (le_of_not_ge h),
    hy.1,by linarith,if_neg h⟩

theorem dist_bary {a b c x : E} {ε u v w : ℝ}
    (ha : dist a x < ε) (hb : dist b x < ε) (hc : dist c x < ε)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sum : u+v+w = 1) :
    dist (u • a + v • b + w • c) x < ε := by
  let M := max (dist a x) (max (dist b x) (dist c x))
  have m : M < ε := max_lt ha (max_lt hb hc)
  have ma : dist a x ≤ M := le_max_left _ _
  have mb : dist b x ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have mc : dist c x ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [dist_eq_norm]
  have e : u • a + v • b + w • c - x = u • (a-x) + v • (b-x) + w • (c-x) := by
    calc
      _ = u • a + v • b + w • c - (u+v+w) • x := by rw [sum,one_smul]
      _ = _ := by module
  rw [e]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ?_
  rw [norm_smul_of_nonneg hu,norm_smul_of_nonneg hv,norm_smul_of_nonneg hw,
    ← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  refine lt_of_le_of_lt (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ma hu)
    (mul_le_mul_of_nonneg_left mb hv)) (mul_le_mul_of_nonneg_left mc hw)) ?_
  rwa [←add_mul,←add_mul,sum,one_mul]

/-- Uniform approximation by a continuous disk whose image lies in finitely many
closed triangles with vertices in the image of the original disk. -/
theorem triangles (H : I × I → E) (ch : Continuous H)
    (seam : ∀ t, H (0,t) = H (1,t)) (center : ∀ s, H (s,1) = H (0,1))
    {ε : ℝ} (he : 0 < ε) :
    ∃ G : I × I → E, Continuous G ∧ (∀ t, G (0,t) = G (1,t)) ∧
    (∀ s, G (s,1) = H (0,1)) ∧ (∀ p, dist (G p) (H p) < ε) ∧
    ∃ S : Set E, S.Finite ∧ S ⊆ Set.range H ∧
    ∀ p, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ u v w : ℝ,
      0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ G p = u • a + v • b + w • c := by
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ch) ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let N := n+1
  have hN : 0 < N := Nat.succ_pos _
  have mesh : 1/(N:ℝ) < δ := by simpa [N] using hn
  let S := (fun k : ℕ × ℕ => value H N k.1 k.2) '' (Iic (N+1) ×ˢ Iic (N+1))
  have data (p : I × I) :
      dist (interp H N p) (H p) < ε ∧
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ u v w : ℝ,
        0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ interp H N p = u • a + v • b + w • c := by
    let i := index N p.1
    let j := index N p.2
    let P : E → Prop := fun z => z ∈ S ∧ dist z (H p) < ε
    have corner (k l : ℕ) (hk : k=i ∨ k=i+1) (hl : l=j ∨ l=j+1) : P (value H N k l) := by
      have hi : i ≤ N := index_le _ _
      have hj : j ≤ N := index_le _ _
      constructor
      · exact ⟨(k,l),⟨show k≤N+1 by omega, show l≤N+1 by omega⟩,rfl⟩
      · apply hclose
        rw [Prod.dist_eq]
        exact max_lt ((node_dist hN p.1 hk).trans_lt mesh) ((node_dist hN p.2 hl).trans_lt mesh)
    obtain ⟨a,⟨ma,da⟩,b,⟨mb,db⟩,c,⟨mc,dc⟩,u,v,w,hu,hv,hw,sum,eq⟩ :=
      tri_bary (P := P) (corner i j (.inl rfl) (.inl rfl)) (corner (i+1) j (.inr rfl) (.inl rfl))
        (corner i (j+1) (.inl rfl) (.inr rfl)) (corner (i+1) (j+1) (.inr rfl) (.inr rfl))
        (coord_bounds N p.1) (coord_bounds N p.2)
    have eg : interp H N p = u • a + v • b + w • c := eq
    exact ⟨by rw [eg]; exact dist_bary da db dc hu hv hw sum,
      a,ma,b,mb,c,mc,u,v,w,hu,hv,hw,sum,eg⟩
  refine ⟨interp H N,interp_cont H N,interp_seam H hN seam,interp_center H hN center,
    fun p => (data p).1,S,((finite_Iic _).prod (finite_Iic _)).image _,?_,fun p => (data p).2⟩
  rintro _ ⟨k,_,rfl⟩
  exact ⟨(node N k.1, node N k.2),rfl⟩

end
end WeakSakuma.Approx

end

section
/-! ## BallAvoid -/

/-!
# Removing a point by one small translation

When the image is contained in finitely many proper affine subspaces,
one can move the entire image away from a prescribed point by translating
all its pieces by the same vector. Compactness allows the straight path
to respect other avoidance conditions as well.
-/

namespace WeakSakuma
open Set
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D ι : Type*}

/-- An arbitrarily small common translation of a finite family of
proper affine subspaces misses a prescribed point. -/
theorem affine_translate [FiniteDimensional ℝ E] [Finite ι]
    (f : D → E) (a : ι → E) (V : ι → Submodule ℝ E)
    (proper : ∀ i, V i ≠ ⊤) (cover : ∀ x, ∃ i, f x - a i ∈ V i)
    (p : E) {ε : ℝ} (he : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ x, f x + v ≠ p := by
  let U (i : ι) := (fun y => y - a i) ⁻¹' (V i : Set E)ᶜ
  have op (i : ι) : IsOpen (U i) := (V i).closed_of_finiteDimensional.isOpen_compl.preimage
    (continuous_id.sub continuous_const)
  have den (i : ι) : Dense (U i) := by
    have empty : interior (V i : Set E) = ∅ := by
      by_contra ne
      exact proper i ((V i).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr ne))
    exact (interior_eq_empty_iff_dense_compl.mp empty).preimage (isOpenMap_sub_right (a i))
  have all (s : Set ι) (hs : s.Finite) : Dense (⋂ i ∈ s, U i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => rw [biInter_empty]; exact dense_univ
    | @insert i s _ _ ih =>
      rw [biInter_insert]
      exact (den i).inter_of_isOpen_left ih (op i)
  obtain ⟨q, hq, small⟩ := (all univ finite_univ).exists_dist_lt p he
  refine ⟨p - q, by rwa [← dist_eq_norm], ?_⟩
  intro x eq
  obtain ⟨i, hi⟩ := cover x
  have nq : q - a i ∉ V i := mem_iInter₂.mp hq i (mem_univ i)
  have xq : f x = q := by
    apply add_right_cancel (b := p - q)
    rw [eq, add_comm q, sub_add_cancel]
  exact nq (xq ▸ hi)

theorem dist_translate_segment (x v : E) (t : I) :
    dist (x + t.val • v) x ≤ ‖v‖ := by
  rw [add_comm, dist_add_self_left, norm_smul_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.property.2

/-- The entire straight translation stays outside the closed obstacle.
On a compact boundary disjoint from the point, it also misses the point.
The final translate misses the point everywhere. -/
theorem ball_avoid [TopologicalSpace D] [CompactSpace D]
    [FiniteDimensional ℝ E] [Finite ι]
    (f : D → E) (cf : Continuous f) (K : Set E) (closed : IsClosed K)
    (off : ∀ x, f x ∉ K)
    (a : ι → E) (V : ι → Submodule ℝ E)
    (proper : ∀ i, V i ≠ ⊤) (cover : ∀ x, ∃ i, f x - a i ∈ V i)
    (p : E) (B : Set D) (compact : IsCompact B) (miss : ∀ x ∈ B, f x ≠ p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ (∀ x, f x + v ≠ p) ∧
      (∀ x (t : I), f x + t.val • v ∉ K) ∧
      ∀ x ∈ B, ∀ t : I, f x + t.val • v ≠ p := by
  have all : range f ⊆ Kᶜ := by rintro _ ⟨x, rfl⟩; exact off x
  have bd : f '' B ⊆ ({p} : Set E)ᶜ := by rintro _ ⟨x, hx, rfl⟩; exact miss x hx
  obtain ⟨r, hr, safe⟩ := (isCompact_range cf).exists_thickening_subset_open
    closed.isOpen_compl all
  obtain ⟨s, hs, edge⟩ := (compact.image cf).exists_thickening_subset_open
    isClosed_singleton.isOpen_compl bd
  obtain ⟨v, small, avoids⟩ := affine_translate f a V proper cover p
    (lt_min he (lt_min hr hs))
  obtain ⟨hv, hvs⟩ := lt_min_iff.mp small
  obtain ⟨vr, vs⟩ := lt_min_iff.mp hvs
  refine ⟨v, hv, avoids, fun x t => ?_, fun x hx t => ?_⟩
  · exact safe (Metric.mem_thickening_iff.mpr ⟨f x, mem_range_self x,
      (dist_translate_segment (f x) v t).trans_lt vr⟩)
  · exact edge (Metric.mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx,
      (dist_translate_segment (f x) v t).trans_lt vs⟩)

end WeakSakuma

end

section
/-! ## Tower -/

/-!
# Descent of the coincidence count in a tower of covers

A stage records the map of the original compact disk into its current
neighborhood. A lift can be restricted to a new neighborhood upstairs.
The count always uses the original pieces of the coincidence relation,
including those from degenerate triangles. No subdivision upstairs is
counted.
-/

namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type*} [TopologicalSpace D]

section Factor
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- A section only above the image. -/
def SectionOver (q : E → X) (f : D → X) : Prop :=
  ∃ s : range f → E, Continuous s ∧ ∀ y, q (s y) = y.val

/-- If a lift preserves all the original identifications, it descends
continuously to the image, even at singular points of the image. -/
theorem factor_lift [CompactSpace D] [T2Space X] {f : D → X} {g : D → E} {q : E → X}
    (cf : Continuous f) (cg : Continuous g) (lift : ∀ x, q (g x) = f x)
    (preserve : ∀ x y, f x = f y → g x = g y) :
    ∃ s : range f → E, Continuous s ∧ (∀ y, q (s y) = y.val) ∧
      s ∘ rangeFactorization f = g := by
  obtain ⟨r,hr⟩ := (rangeFactorization_surjective (f := f)).hasRightInverse
  have value (y : range f) : f (r y) = y.val := congrArg Subtype.val (hr y)
  have eq : (g ∘ r) ∘ rangeFactorization f = g := by
    funext x
    exact preserve _ _ (value (rangeFactorization f x))
  have quotient := IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
    cf.rangeFactorization
  exact ⟨g ∘ r,quotient.continuous_iff.mpr (eq.symm ▸ cg),
    fun y => (lift _).trans (value y),eq⟩

/-- The identity and a section followed backwards along the projection
are lifts agreeing at a point. Thus a connected cover with a section is
one-to-one. This works for any number of sheets. -/
theorem injective_of_section [PreconnectedSpace E] {q : E → X} (cover : IsCoveringMap q)
    {s : X → E} (cs : Continuous s) (hs : ∀ x, q (s x) = x) : Injective q := by
  intro x y h
  have eq : s ∘ q = id := cover.eq_of_comp_eq (cs.comp cover.continuous) continuous_id
    (funext fun z => hs (q z)) (s (q x)) (congrArg s (hs _))
  exact (congrFun eq x).symm.trans ((congrArg s h).trans (congrFun eq y))

omit [TopologicalSpace D] in
theorem no_section_surjective [PreconnectedSpace E] {q : E → X}
    (cover : IsCoveringMap q) (multi : ¬ Injective q)
    {f : D → X} (onto : Surjective f) : ¬ SectionOver q f := by
  rintro ⟨s,cs,hs⟩
  let lift (x : X) : range f := ⟨x,onto x⟩
  exact multi (injective_of_section cover (cs.comp (show Continuous lift from
    continuous_id.subtype_mk _)) (fun x => hs (lift x)))

end Factor

/-- The codomain can change at every level. -/
structure Stage (D : Type*) [TopologicalSpace D] where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  f : D → X
  cf : Continuous f

attribute [instance] Stage.top Stage.haus

/-- One allowed ascent. The inclusion permits trimming the next stage to
a neighborhood of the lifted image. -/
structure Ascent (A B : Stage D) where
  E : Type
  [top : TopologicalSpace E]
  q : E → A.X
  cover : IsCoveringMap q
  j : B.X → E
  cj : Continuous j
  inj : Injective j
  lift : ∀ x, q (j (B.f x)) = A.f x
  obstruction : ¬ SectionOver q A.f

attribute [instance] Ascent.top

variable {A B C : Stage D} {ι : Type*}

/-- The lift can destroy identifications, but cannot create any. -/
theorem Ascent.down (u : Ascent A B) {x y : D} (eq : B.f x = B.f y) : A.f x = A.f y :=
  (u.lift x).symm.trans ((congrArg (u.q ∘ u.j) eq).trans (u.lift y))

theorem Ascent.loss [CompactSpace D] (u : Ascent A B) :
    ∃ x y, A.f x = A.f y ∧ B.f x ≠ B.f y := by
  by_contra! h
  obtain ⟨s,cs,hs,_⟩ := factor_lift A.cf (u.cj.comp B.cf) u.lift
    (fun x y eq => congrArg u.j (h x y eq))
  exact u.obstruction ⟨s,cs,hs⟩

/-- Propagation of equality on a whole connected piece uses uniqueness
of continuous lifts. This applies at every level, irrespective of whether
the map there is affine. -/
theorem Ascent.propagate (u : Ascent A B) {S : Set (D × D)} (conn : IsPreconnected S)
    (base : ∀ p ∈ S, A.f p.1 = A.f p.2) {a : D × D}
    (ha : a ∈ S) (eq : B.f a.1 = B.f a.2) :
    ∀ p ∈ S, B.f p.1 = B.f p.2 := by
  let r : D × D → u.E := fun p => u.j (B.f p.1)
  let s : D × D → u.E := fun p => u.j (B.f p.2)
  have cr : Continuous r := u.cj.comp (B.cf.comp continuous_fst)
  have cs : Continuous s := u.cj.comp (B.cf.comp continuous_snd)
  have both : EqOn (u.q ∘ r) (u.q ∘ s) S := fun p hp =>
    (u.lift p.1).trans ((base p hp).trans (u.lift p.2).symm)
  have same := u.cover.eqOn_of_comp_eqOn conn cr.continuousOn cs.continuousOn
    both ha (congrArg u.j eq)
  exact fun p hp => u.inj (same hp)

def Survives (P : ι → Set (D × D)) (A : Stage D) (i : ι) : Prop :=
  ∃ p ∈ P i, A.f p.1 = A.f p.2

/-- An invariant of the whole tower. Every present coincidence lies in
an original piece. On each such piece equality holds everywhere or nowhere. -/
structure Tracks (P : ι → Set (D × D)) (A : Stage D) : Prop where
  covers : ∀ x y, A.f x = A.f y → ∃ i, (x,y) ∈ P i
  whole : ∀ i, Survives P A i → ∀ p ∈ P i, A.f p.1 = A.f p.2

variable {P : ι → Set (D × D)}

theorem Tracks.up (h : Tracks P A) (conn : ∀ i, IsPreconnected (P i))
    (u : Ascent A B) : Tracks P B where
  covers x y eq := h.covers x y (u.down eq)
  whole i hi := by
    obtain ⟨p,hp,eq⟩ := hi
    exact u.propagate (conn i) (h.whole i ⟨p,hp,u.down eq⟩) hp eq

section Count
variable [Fintype ι]

def alive (P : ι → Set (D × D)) (A : Stage D) : Finset ι := by
  classical
  exact Finset.univ.filter (Survives P A)

theorem mem_alive {i : ι} : i ∈ alive P A ↔ Survives P A i := by
  classical
  simp [alive]

theorem Tracks.decrease [CompactSpace D] (h : Tracks P A)
    (conn : ∀ i, IsPreconnected (P i)) (u : Ascent A B) :
    (alive P B).card < (alive P A).card := by
  have sub : alive P B ⊆ alive P A := by
    intro i hi
    obtain ⟨p,hp,eq⟩ := mem_alive.mp hi
    exact mem_alive.mpr ⟨p,hp,u.down eq⟩
  obtain ⟨x,y,eq,loss⟩ := u.loss
  obtain ⟨i,hi⟩ := h.covers x y eq
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨i,mem_alive.mpr ⟨(x,y),hi,eq⟩,fun hs =>
    loss ((h.up conn u).whole i (mem_alive.mp hs) (x,y) hi)⟩

end Count

/-- The relation R can impose triangulation, collar or other geometric
requirements in addition to the topological ascent. -/
inductive Chain (R : Stage D → Stage D → Prop) : Stage D → Stage D → ℕ → Prop
  | nil (A : Stage D) : Chain R A A 0
  | cons {A B C : Stage D} {n : ℕ} : R A B → Chain R B C n → Chain R A C (n+1)

section Termination

variable [CompactSpace D] [Fintype ι] {R : Stage D → Stage D → Prop}

/-- A full accounting inequality, retaining the final coincidence count. -/
theorem Chain.length_bound (step : ∀ A B, R A B → Nonempty (Ascent A B))
    (conn : ∀ i, IsPreconnected (P i)) {m : ℕ} (chain : Chain R A B m)
    (tr : Tracks P A) : m + (alive P B).card ≤ (alive P A).card := by
  induction chain with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨u⟩ := step _ _ h
    have dec := tr.decrease conn u
    have rest := ih (tr.up conn u)
    omega

/-- There exists a finite tower with no allowed extension at its top. -/
theorem terminal (step : ∀ A B, R A B → Nonempty (Ascent A B))
    (conn : ∀ i, IsPreconnected (P i)) (tr : Tracks P A) :
    ∃ (B : Stage D) (m : ℕ), Chain R A B m ∧ (∀ C, ¬ R B C) ∧
      m + (alive P B).card ≤ (alive P A).card := by
  suffices all : ∀ k : ℕ, ∀ S : Stage D, Tracks P S → (alive P S).card ≤ k →
      ∃ (B : Stage D) (m : ℕ), Chain R S B m ∧ (∀ C, ¬ R B C) by
    obtain ⟨B,m,t,done⟩ := all _ A tr le_rfl
    exact ⟨B,m,t,done,t.length_bound step conn tr⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S t h
    by_cases next : ∃ T, R S T
    · obtain ⟨T,ht⟩ := next
      obtain ⟨u⟩ := step _ _ ht
      have dec := (t.decrease conn u).trans_le h
      obtain ⟨B,m,c,done⟩ := ih _ dec T (t.up conn u) le_rfl
      exact ⟨B,m+1,.cons ht c,done⟩
    exact ⟨S,0,.nil S,fun T hT => next ⟨T,hT⟩⟩

end Termination

section Triangles

variable {n : ℕ} (A : Stage D) (U : Fin n → Set D)

/-- Ordered pairs of original triangles suffice throughout the tower. -/
def coincidences (i : Fin n × Fin n) : Set (D × D) :=
  {p | p.1 ∈ U i.1 ∧ p.2 ∈ U i.2 ∧ A.f p.1 = A.f p.2}

theorem tracks_initial (cover : ∀ x, ∃ i, x ∈ U i) :
    Tracks (coincidences A U) A where
  covers x y eq := by
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨j,hj⟩ := cover y
    exact ⟨(i,j),hi,hj,eq⟩
  whole _ _ _ hp := hp.2.2

variable [CompactSpace D] {R : Stage D → Stage D → Prop}

theorem tower_bound (cover : ∀ x, ∃ i, x ∈ U i)
    (conn : ∀ i, IsPreconnected (coincidences A U i))
    (step : ∀ S T, R S T → Nonempty (Ascent S T)) {m : ℕ} (chain : Chain R A B m) :
    m + (alive (coincidences A U) B).card ≤ n^2 := by
  apply (chain.length_bound step conn (tracks_initial A U cover)).trans
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    (alive (coincidences A U) A).card_le_univ

theorem terminal_tower (cover : ∀ x, ∃ i, x ∈ U i)
    (conn : ∀ i, IsPreconnected (coincidences A U i))
    (step : ∀ S T, R S T → Nonempty (Ascent S T)) :
    ∃ (B : Stage D) (m : ℕ), Chain R A B m ∧ (∀ C, ¬ R B C) ∧ m ≤ n^2 := by
  obtain ⟨B,m,t,done,_⟩ := terminal step conn (tracks_initial A U cover)
  exact ⟨B,m,t,done,(Nat.le_add_right _ _).trans (tower_bound A U cover conn step t)⟩

end Triangles

section Affine

/-- Continuous parametrizations of convex pieces of the disk with affine
values in the initial ambient coordinates. No injectivity of the
parametrizations or of the affine maps is needed. -/
structure Charts (A : Stage D) (n : ℕ) (V W : Type*) [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] where
  cell : Fin n → Set V
  convex : ∀ i, Convex ℝ (cell i)
  chart : Fin n → V → D
  cont : ∀ i, ContinuousOn (chart i) (cell i)
  cover : ∀ x, ∃ i, x ∈ chart i '' cell i
  coord : A.X → W
  inj : Injective coord
  affine : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    coord (A.f (chart i (a • x + b • y))) =
      a • coord (A.f (chart i x)) + b • coord (A.f (chart i y))

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W]

/-- On a pair of original triangles the coincidence piece is the
continuous image of a convex set, even for degenerate affine images. -/
theorem Charts.connected (c : Charts A n V W) (ij : Fin n × Fin n) :
    IsPreconnected (coincidences A (fun i => c.chart i '' c.cell i) ij) := by
  obtain ⟨i,j⟩ := ij
  let P : Set (V × V) :=
    {p | p.1 ∈ c.cell i ∧ p.2 ∈ c.cell j ∧ A.f (c.chart i p.1) = A.f (c.chart j p.2)}
  have cv : Convex ℝ P := by
    intro x hx y hy a b ha hb h
    refine ⟨c.convex i hx.1 hy.1 ha hb h,c.convex j hx.2.1 hy.2.1 ha hb h,?_⟩
    apply c.inj
    change c.coord (A.f (c.chart i (a • x.1 + b • y.1))) =
      c.coord (A.f (c.chart j (a • x.2 + b • y.2)))
    rw [c.affine i _ hx.1 _ hy.1 _ _ ha hb h,c.affine j _ hx.2.1 _ hy.2.1 _ _ ha hb h,
      hx.2.2,hy.2.2]
  let e := Prod.map (c.chart i) (c.chart j)
  have ce : ContinuousOn e P :=
    ((c.cont i).prodMap (c.cont j)).mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have eq : coincidences A (fun k => c.chart k '' c.cell k) (i,j) = e '' P := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,same⟩
      change c.chart i x = p.1 at ex
      change c.chart j y = p.2 at ey
      exact ⟨(x,y),⟨hx,hy,by change A.f (c.chart i x) = A.f (c.chart j y); rw [ex,ey,same]⟩,
        Prod.ext ex ey⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.1,hx.1,rfl⟩,⟨x.2,hx.2.1,rfl⟩,hx.2.2⟩
  rw [eq]
  exact cv.isPreconnected.image _ ce

/-- Any ascent rule for these original pieces eventually terminates. -/
theorem Charts.terminal [CompactSpace D] (c : Charts A n V W)
    {R : Stage D → Stage D → Prop} (step : ∀ S T, R S T → Nonempty (Ascent S T)) :
    ∃ (B : Stage D) (m : ℕ), Chain R A B m ∧ (∀ C, ¬ R B C) ∧ m ≤ n^2 :=
  terminal_tower A _ c.cover c.connected step

end Affine

open unitInterval

/-- A homotopy from a map into the image to the identity is sufficient.
No relative condition is imposed on its intermediate maps. -/
def Deforms (A : Stage D) : Prop :=
  ∃ H : C(I × A.X, A.X), (∀ x, H (0,x) ∈ range A.f) ∧ (∀ x, H (1,x) = x)

structure ConnectedCover (X : Type) [TopologicalSpace X] where
  E : Type
  [top : TopologicalSpace E]
  [haus : T2Space E]
  [conn : ConnectedSpace E]
  q : E → X
  cov : IsCoveringMap q
  onto : Surjective q
  multi : ¬ Injective q

attribute [instance] ConnectedCover.top ConnectedCover.haus ConnectedCover.conn

/-- The optional restriction to exactly two sheets. -/
def ConnectedCover.Two {X : Type} [TopologicalSpace X] (p : ConnectedCover X) : Prop :=
  ∀ x, ∃ u v, u ≠ v ∧ p.q u = x ∧ p.q v = x ∧ ∀ y, p.q y = x → y = u ∨ y = v

/-- The next stage contains a copy of the lift. The trimming hypothesis
can incorporate all geometric conditions needed by the argument. -/
def Trimmable (good : Stage D → Prop) (A : Stage D) (p : ConnectedCover A.X) : Prop :=
  ∀ g : D → p.E, Continuous g → (∀ x, p.q (g x) = A.f x) →
    ∃ B : Stage D, good B ∧ ∃ j : B.X → p.E, Continuous j ∧ Injective j ∧ j ∘ B.f = g

/-- A genuine ascent through a connected cover selected by the rule.
Each stage is required to be admissible in its own right. -/
def Move (good : Stage D → Prop) (rule : ∀ A : Stage D, ConnectedCover A.X → Prop)
    (A B : Stage D) : Prop :=
  good A ∧ good B ∧ ∃ p : ConnectedCover A.X, rule A p ∧
    ∃ j : B.X → p.E, Continuous j ∧ Injective j ∧ ∀ x, p.q (j (B.f x)) = A.f x

theorem Chain.good {good : Stage D → Prop} {rule : ∀ A : Stage D, ConnectedCover A.X → Prop}
    {m : ℕ} (c : Chain (Move good rule) A B m) (ha : good A) : good B := by
  induction c with
  | nil => exact ha
  | cons h _ ih => exact ih h.2.1

/-- A section over the image would extend, up to homotopy on the image,
to a global section by lifting the given deformation. -/
theorem no_section_deforms (deform : Deforms A) (p : ConnectedCover A.X) :
    ¬ SectionOver p.q A.f := by
  obtain ⟨H,start,finish⟩ := deform
  rintro ⟨s,cs,hs⟩
  let r : A.X → range A.f := fun x => ⟨H (0,x),start x⟩
  have cr : Continuous r := (H.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  let t : C(A.X,p.E) := ⟨s ∘ r,cs.comp cr⟩
  have zero : ∀ x, H (0,x) = p.q (t x) := fun x => (hs (r x)).symm
  let G := p.cov.liftHomotopy H t zero
  have c : Continuous (fun x => G (1,x)) :=
    G.continuous.comp (continuous_const.prodMk continuous_id)
  apply p.multi
  apply injective_of_section p.cov c
  intro x
  exact (congrFun (p.cov.liftHomotopy_lifts H t zero) (1,x)).trans (finish x)

/-- The lift of a disk exists from contractibility alone. -/
theorem lift_disk [ContractibleSpace D] (A : Stage D) (p : ConnectedCover A.X) :
    ∃ g : D → p.E, Continuous g ∧ ∀ x, p.q (g x) = A.f x := by
  let f : C(D,A.X) := ⟨A.f,A.cf⟩
  obtain ⟨x,hom⟩ := (id_nullhomotopic D).comp_right f
  obtain ⟨H⟩ := hom.symm
  obtain ⟨e,he⟩ := p.onto x
  let t := ContinuousMap.const D e
  have zero : ∀ y, H (0,y) = p.q (t y) := fun y => (H.map_zero_left y).trans he.symm
  let G := p.cov.liftHomotopy H.toContinuousMap t zero
  refine ⟨fun y => G (1,y),G.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  exact fun y => (congrFun (p.cov.liftHomotopy_lifts H.toContinuousMap t zero)
    (1,y)).trans (H.map_one_left y)

section Last

variable [CompactSpace D] [ContractibleSpace D]
variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The terminal stage has no connected multi-sheeted cover of the
specified kind. The outstanding neighborhood construction is isolated
in the hypotheses on the admissible stages. -/
theorem last_stage (c : Charts A n V W) (good : Stage D → Prop)
    (rule : ∀ S : Stage D, ConnectedCover S.X → Prop) (start : good A)
    (deform : ∀ S, good S → Deforms S)
    (trim : ∀ S, good S → ∀ p, rule S p → Trimmable good S p) :
    ∃ (B : Stage D) (m : ℕ), Chain (Move good rule) A B m ∧ good B ∧ m ≤ n^2 ∧
      ∀ p, ¬ rule B p := by
  have step : ∀ S T, Move good rule S T → Nonempty (Ascent S T) := by
    rintro S T ⟨hS,_,p,_,j,cj,inj,he⟩
    exact ⟨{
      E := p.E
      q := p.q
      cover := p.cov
      j := j
      cj := cj
      inj := inj
      lift := he
      obstruction := no_section_deforms (deform S hS) p }⟩
  obtain ⟨B,m,t,stop,bound⟩ := c.terminal step
  have gb := t.good start
  refine ⟨B,m,t,gb,bound,?_⟩
  intro p hp
  obtain ⟨g,cg,hg⟩ := lift_disk B p
  obtain ⟨C,gC,j,cj,inj,eq⟩ := trim B gb p hp g cg hg
  apply stop C
  exact ⟨gb,gC,p,hp,j,cj,inj,fun x => (congrArg p.q (congrFun eq x)).trans (hg x)⟩

theorem last_double_cover (c : Charts A n V W) (good : Stage D → Prop) (start : good A)
    (deform : ∀ S, good S → Deforms S)
    (trim : ∀ S, good S → ∀ p : ConnectedCover S.X, p.Two → Trimmable good S p) :
    ∃ (B : Stage D) (m : ℕ), Chain (Move good (fun _ p => p.Two)) A B m ∧
      good B ∧ m ≤ n^2 ∧ ∀ p : ConnectedCover B.X, ¬ p.Two :=
  last_stage c good (fun _ p => p.Two) start deform trim

end Last
end
end WeakSakuma.Tower

end

section
/-! ## Terminal -/

/-!
# The terminal finite chain argument

All coefficients are bits. The cochains are functions on finite index
sets, and chains are linear functionals on cochains. The columns of the
last coboundary matrix record the incident tetrahedra, with one extra
row for each boundary component. A boundary face joins its tetrahedron
to the extra row for its component.
-/

namespace WeakSakuma.Terminal

open Module
noncomputable section

abbrev Bit := ZMod 2
abbrev Bits (I : Type) := I → Bit
abbrev Vec (n : ℕ) := Bits (Fin n)

variable {I J : Type} [Fintype I] [Fintype J]

/-- The elementary cochain at one simplex. -/
def atom {A : Type} [Fintype A] (i : A) : Bits A := Pi.basisFun Bit A i

/-- An incidence graph contains the step i to j if one column has
exactly the two indicated entries (in characteristic two). -/
def Across (d : Bits I →ₗ[Bit] Bits J) (i j : J) : Prop :=
  ∃ e : I, d (atom e) = atom i + atom j

def Joined (d : Bits I →ₗ[Bit] Bits J) : Prop :=
  ∃ root : J, ∀ j, Relation.ReflTransGen (Across d) root j

theorem cancel_bit {x y : Bit} (h : x + y = 0) : x = y :=
  (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two y)

/-- A cycle has constant coefficients on each component of the
adjacency graph. -/
theorem propagate (d : Bits I →ₗ[Bit] Bits J) {φ : Dual Bit (Bits J)}
    (cycle : d.dualMap φ = 0) {i j : J} (path : Relation.ReflTransGen (Across d) i j) :
    φ (atom i) = φ (atom j) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,he⟩ := step
    have z : φ (d (atom e)) = 0 := DFunLike.congr_fun cycle (atom e)
    rw [he, map_add] at z
    exact ih.trans (cancel_bit z)

/-- For a connected dual graph, one bit suffices to specify a cycle. -/
theorem kernel_bound {d : Bits I →ₗ[Bit] Bits J} (conn : Joined d) :
    finrank Bit (LinearMap.ker d.dualMap) ≤ 1 := by
  obtain ⟨root,paths⟩ := conn
  let eval : LinearMap.ker d.dualMap →ₗ[Bit] Bit :=
    { toFun := fun φ => φ.val (atom root)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective eval := by
    intro φ ψ he
    apply Subtype.ext
    apply (Pi.basisFun Bit J).ext
    intro j
    exact ((propagate d (LinearMap.mem_ker.mp φ.property) (paths j)).symm.trans he).trans
      (propagate d (LinearMap.mem_ker.mp ψ.property) (paths j))
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

theorem rank_bound {d : Bits I →ₗ[Bit] Bits J} (conn : Joined d) :
    Fintype.card J ≤ finrank Bit (LinearMap.range d) + 1 := by
  have h := d.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    finrank_pi] at h
  exact h ▸ Nat.add_le_add_left (kernel_bound conn) _

/-- A boundary facet forces the common coefficient to vanish. -/
theorem full_rank {d : Bits I →ₗ[Bit] Bits J} (conn : Joined d)
    (single : ∃ (e : I) (j : J), d (atom e) = atom j) :
    finrank Bit (LinearMap.range d) = Fintype.card J := by
  obtain ⟨root,paths⟩ := conn
  obtain ⟨e,j,he⟩ := single
  have zero : LinearMap.ker d.dualMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro φ h
    have z : φ (d (atom e)) = 0 := DFunLike.congr_fun h (atom e)
    rw [he] at z
    apply (Pi.basisFun Bit J).ext
    intro i
    exact ((propagate d h (paths i)).symm.trans (propagate d h (paths j))).trans z
  have h := d.dualMap.finrank_range_add_finrank_ker
  rw [zero, LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, finrank_pi] at h
  simpa using h

/-- A two-skeleton. No local manifold conditions are imposed here. -/
structure Skeleton where
  v : ℕ
  e : ℕ
  f : ℕ
  left : Fin e → Fin v
  right : Fin e → Fin v
  i : Fin f → Fin e
  j : Fin f → Fin e
  k : Fin f → Fin e

def readBit {A : Type} (i : A) : Bits A →ₗ[Bit] Bit := LinearMap.proj i

namespace Skeleton
variable (S : Skeleton)

/-- The edge and triangle coboundaries, written as incidence matrices. -/
def d₀ : Vec S.v →ₗ[Bit] Vec S.e :=
  LinearMap.pi fun a => readBit (S.left a) + readBit (S.right a)

def d₁ : Vec S.e →ₗ[Bit] Vec S.f :=
  LinearMap.pi fun b => readBit (S.i b) + readBit (S.j b) + readBit (S.k b)

def chi : ℤ := S.v - (S.e : ℤ) + S.f

def Ends (e : Fin S.e) (u v : Fin S.v) : Prop :=
  (S.left e = u ∧ S.right e = v) ∨ (S.left e = v ∧ S.right e = u)

def VertexJoined : Prop :=
  ∃ r : Fin S.v, ∀ v, Relation.ReflTransGen (fun u w => ∃ e, S.Ends e u w) r v

def Triangles : Prop :=
  ∀ t, ∃ u v w, S.Ends (S.i t) u v ∧ S.Ends (S.j t) v w ∧ S.Ends (S.k t) w u

/-- The condition when the double-cover construction stops. -/
def AllExact : Prop :=
  ∀ x : Fin S.e → Bit, (∀ t, x (S.i t) + x (S.j t) + x (S.k t) = 0) →
    ∃ y : Fin S.v → Bit, ∀ a, y (S.left a) + y (S.right a) = x a

theorem allExact_iff :
    S.AllExact ↔ LinearMap.ker S.d₁ ≤ LinearMap.range S.d₀ := by
  constructor
  · intro h x hx
    obtain ⟨y,hy⟩ := h x (congrFun (LinearMap.mem_ker.mp hx))
    exact ⟨y,funext hy⟩
  · intro h x hx
    obtain ⟨y,hy⟩ := h (show x ∈ LinearMap.ker S.d₁ from LinearMap.mem_ker.mpr (funext hx))
    exact ⟨y,congrFun hy⟩

theorem onEnds {a u v} (ends : S.Ends a u v) (y : Vec S.v) :
    S.d₀ y a = y u + y v := by
  change y (S.left a) + y (S.right a) = _
  rcases ends with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
  rw [p,q,add_comm]

theorem complex (tri : S.Triangles) :
    LinearMap.range S.d₀ ≤ LinearMap.ker S.d₁ := by
  rintro _ ⟨y,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  obtain ⟨u,v,w,p,q,r⟩ := tri t
  change S.d₀ y (S.i t) + S.d₀ y (S.j t) + S.d₀ y (S.k t) = 0
  rw [S.onEnds p,S.onEnds q,S.onEnds r]
  have l : y u + y v + (y v + y w) + (y w + y u) =
      (y u + y u) + (y v + y v) + (y w + y w) := by ac_rfl
  simp only [l,ZModModule.add_self]

theorem vertex_bound (conn : S.VertexJoined) :
    finrank Bit (LinearMap.ker S.d₀) ≤ 1 := by
  obtain ⟨r,paths⟩ := conn
  let eval := (LinearMap.proj (R := Bit) (φ := fun _ : Fin S.v => Bit) r).domRestrict
    (LinearMap.ker S.d₀)
  have const (x : LinearMap.ker S.d₀) (v : Fin S.v) : x.val r = x.val v := by
    have path := paths v
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨e,ends⟩ := step
      have z : S.d₀ x.val e = 0 := congrFun (LinearMap.mem_ker.mp x.property) e
      rw [S.onEnds ends] at z
      exact ih.trans (cancel_bit z)
  have inj : Function.Injective eval := by
    intro x y h
    apply Subtype.ext
    funext v
    exact ((const x v).symm.trans h).trans (const y v)
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

theorem vertex_lower (v : Fin S.v) :
    1 ≤ finrank Bit (LinearMap.ker S.d₀) := by
  let const : Bit →ₗ[Bit] Vec S.v := LinearMap.pi fun _ => LinearMap.id
  have into (x : Bit) : const x ∈ LinearMap.ker S.d₀ := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact ZModModule.add_self x
  have inj : Function.Injective (const.codRestrict _ into) :=
    fun _ _ h => congrFun (congrArg Subtype.val h) v
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj


theorem edgeRank :
    finrank Bit (LinearMap.range S.d₁) + finrank Bit (LinearMap.ker S.d₁) = S.e := by
  simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using S.d₁.finrank_range_add_finrank_ker

theorem vertexRank :
    finrank Bit (LinearMap.range S.d₀) + finrank Bit (LinearMap.ker S.d₀) = S.v := by
  simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using S.d₀.finrank_range_add_finrank_ker

structure Surface : Prop where
  triangles : S.Triangles
  vertices : S.VertexJoined
  faces : Joined S.d₁

theorem surface_bound (h : S.Surface) : S.chi ≤ 2 := by
  have a := S.vertex_bound h.vertices
  have b : S.f ≤ finrank Bit (LinearMap.range S.d₁) + 1 := by
    simpa only [Fintype.card_fin] using rank_bound h.faces
  have c := Submodule.finrank_mono (S.complex h.triangles)
  have d := S.edgeRank
  have e := S.vertexRank
  unfold chi
  omega

theorem surface_exact (h : S.Surface) (eq : S.chi = 2) : S.AllExact := by
  have a := S.vertex_bound h.vertices
  have b : S.f ≤ finrank Bit (LinearMap.range S.d₁) + 1 := by
    simpa only [Fintype.card_fin] using rank_bound h.faces
  have c := Submodule.finrank_mono (S.complex h.triangles)
  have d := S.edgeRank
  have e := S.vertexRank
  unfold chi at eq
  have dim : finrank Bit (LinearMap.range S.d₀) = finrank Bit (LinearMap.ker S.d₁) := by omega
  exact S.allExact_iff.mpr (Submodule.eq_of_le_of_finrank_eq (S.complex h.triangles) dim).ge

def HasBoundary : Prop :=
  ∃ (e : Fin S.e) (t : Fin S.f), S.d₁ (atom e) = atom t

theorem cut_surface_bound (h : S.Surface) (bd : S.HasBoundary) : S.chi ≤ 1 := by
  have a := S.vertex_bound h.vertices
  have b : finrank Bit (LinearMap.range S.d₁) = S.f := by
    simpa only [Fintype.card_fin] using full_rank h.faces bd
  have c := Submodule.finrank_mono (S.complex h.triangles)
  have d := S.edgeRank
  have e := S.vertexRank
  unfold chi
  omega


end Skeleton

/-- Rows on the left are the tetrahedra of a neighborhood. Rows
on the right are its boundary components, indexed by the same finite
type as their surface triangulations. -/
structure Level where
  sk : Skeleton
  t : ℕ
  c : ℕ
  rows : (Fin t ⊕ Fin c) → Finset (Fin sk.f)
  surface : Fin c → Skeleton

namespace Level
variable (N : Level)

abbrev Row := Fin N.t ⊕ Fin N.c

def chi : ℤ := N.sk.chi - N.t

/-- Augment the tetrahedral coboundary by evaluating a face cochain
on every boundary component. -/
def d₂ : Vec N.sk.f →ₗ[Bit] Bits N.Row :=
  LinearMap.pi fun j => ∑ i ∈ N.rows j, readBit i

theorem d₂_apply (x : Vec N.sk.f) (j : N.Row) :
    N.d₂ x j = ∑ i ∈ N.rows j, x i := by
  change (∑ i ∈ N.rows j, readBit i) x = _
  rw [LinearMap.sum_apply]
  rfl

/-- Local chain conditions. Parity is tested on the elementary
edge cochains, one row at a time. -/
structure Incidence : Prop where
  vertex : Nonempty (Fin N.sk.v)
  parity : ∀ (j : N.Row) (e : Fin N.sk.e),
    ∑ i ∈ N.rows j, N.sk.d₁ (atom e) i = 0
  interior : ∃ r : Fin N.t, ∀ i,
    Relation.ReflTransGen (fun u v : Fin N.t => Across N.d₂ (.inl u) (.inl v)) r i
  touches : ∀ b : Fin N.c, ∃ i : Fin N.t, Across N.d₂ (.inl i) (.inr b)

theorem joined (h : N.Incidence) : Joined N.d₂ := by
  obtain ⟨r,hr⟩ := h.interior
  have left (i : Fin N.t) :
      Relation.ReflTransGen (Across N.d₂) (.inl r) (.inl i) :=
    Relation.ReflTransGen.lift Sum.inl (fun _ _ h => h) _ _ (hr i)
  refine ⟨.inl r,?_⟩
  rintro (i|b)
  · exact left i
  obtain ⟨i,e⟩ := h.touches b
  exact (left i).tail e

/-- The boundary of each augmented row is zero. -/
theorem complex (h : N.Incidence) :
    LinearMap.range N.sk.d₁ ≤ LinearMap.ker N.d₂ := by
  have eq : N.d₂.comp N.sk.d₁ = 0 := by
    apply (Pi.basisFun Bit (Fin N.sk.e)).ext
    intro e
    funext j
    rw [LinearMap.comp_apply, N.d₂_apply]
    exact h.parity j e
  rintro _ ⟨x,rfl⟩
  exact LinearMap.mem_ker.mpr (DFunLike.congr_fun eq x)

/-- The space of augmented three-cycles has dimension at most one.
In particular no independent subset of the boundary components is
lost beyond the one possible common relation. -/
theorem augmented_kernel (h : N.Incidence) :
    finrank Bit (LinearMap.ker N.d₂.dualMap) ≤ 1 :=
  kernel_bound (N.joined h)

/-- A relation involving only tetrahedra has no nonzero coefficients
as soon as the boundary is nonempty. -/
theorem relative_zero (h : N.Incidence) (b : Fin N.c)
    (φ : Dual Bit (Bits N.Row)) (cycle : N.d₂.dualMap φ = 0)
    (vanish : φ (atom (.inr b)) = 0) : φ = 0 := by
  obtain ⟨r,paths⟩ := N.joined h
  apply (Pi.basisFun Bit N.Row).ext
  intro i
  exact ((propagate N.d₂ cycle (paths i)).symm.trans
    (propagate N.d₂ cycle (paths (.inr b)))).trans vanish

/-- Rank-nullity for the augmented incidence matrix gives the Euler
lower bound directly, without a choice of homology representatives. -/
theorem chi_lower (h : N.Incidence) (terminal : N.sk.AllExact) :
    (N.c : ℤ) ≤ N.chi := by
  obtain ⟨v⟩ := h.vertex
  have a := N.sk.vertex_lower v
  have b := N.sk.vertexRank
  have c := N.sk.edgeRank
  have d := Submodule.finrank_mono (N.sk.allExact_iff.mp terminal)
  have e := Submodule.finrank_mono (N.complex h)
  have f : finrank Bit (LinearMap.range N.d₂) + finrank Bit (LinearMap.ker N.d₂) =
      N.sk.f := by
    simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using N.d₂.finrank_range_add_finrank_ker
  have g : N.t + N.c ≤ finrank Bit (LinearMap.range N.d₂) + 1 := by
    simpa only [Row,Fintype.card_sum,Fintype.card_fin] using rank_bound (N.joined h)
  unfold chi Skeleton.chi
  omega

/-- Counts of the double. The shared boundary simplices are counted once. -/
def dv : ℤ := 2 * (N.sk.v : ℤ) - ∑ b, ((N.surface b).v : ℤ)
def de : ℤ := 2 * (N.sk.e : ℤ) - ∑ b, ((N.surface b).e : ℤ)
def df : ℤ := 2 * (N.sk.f : ℤ) - ∑ b, ((N.surface b).f : ℤ)
def dt : ℤ := 2 * (N.t : ℤ)

/-- Face incidences before doubling. Every face belongs to exactly
two rows, either two tetrahedra or a tetrahedron and a surface. -/
structure Faces : Prop where
  tet : ∀ i, (N.rows (.inl i)).card = 4
  boundary : ∀ b, (N.rows (.inr b)).card = (N.surface b).f
  two : ∀ i : Fin N.sk.f, ∑ j : N.Row, (if i ∈ N.rows j then (1 : ℤ) else 0) = 2

theorem paired_faces (h : N.Faces) : N.df = 2*N.dt := by
  have eq : ∑ j : N.Row, ((N.rows j).card : ℤ) = (N.sk.f : ℤ) * 2 := by
    calc
      _ = ∑ j : N.Row, ∑ i : Fin N.sk.f, (if i ∈ N.rows j then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp [h.two]
  rw [Fintype.sum_sum_type] at eq
  simp only [h.tet,h.boundary,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at eq
  unfold df dt
  omega

/-- Each vertex link has Euler count two. The three totals are the
incidences of vertices with edges, triangles and tetrahedra of the double. -/
structure Links : Prop where
  data : ∃ (n : ℕ) (v e f : Fin n → ℤ), (n : ℤ) = N.dv ∧
    (∀ i, v i - e i + f i = 2) ∧
    (∑ i, v i) = 2*N.de ∧ (∑ i, e i) = 3*N.df ∧ (∑ i, f i) = 4*N.dt

theorem link_equation (h : N.Links) : 2*N.dv = 2*N.de - 3*N.df + 4*N.dt := by
  obtain ⟨n,v,e,f,hn,count,hv,he,hf⟩ := h.data
  have eq : ∑ i, (v i - e i + f i) = ∑ _ : Fin n, (2 : ℤ) :=
    Finset.sum_congr rfl (fun i _ => count i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hv, he, hf] at eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hn] at eq
  omega

theorem double_zero (h : N.Faces) (l : N.Links) :
    N.dv - N.de + N.df - N.dt = 0 := by
  have := N.paired_faces h
  have := N.link_equation l
  omega

theorem double_count (h : N.Faces) (l : N.Links) :
    ∑ b, (N.surface b).chi = 2*N.chi := by
  have eq := N.double_zero h l
  unfold dv de df dt at eq
  unfold chi Skeleton.chi
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  omega

structure Geometry : Prop where
  incidence : N.Incidence
  faces : N.Faces
  links : N.Links
  components : ∀ b, (N.surface b).Surface

/-- Every boundary component at the terminal level has Euler
characteristic two. -/
theorem boundary_chi (h : N.Geometry) (terminal : N.sk.AllExact) (b : Fin N.c) :
    (N.surface b).chi = 2 := by
  have le (i) := (N.surface i).surface_bound (h.components i)
  apply (le b).eq_of_not_lt
  intro lt
  have strict : ∑ i, (N.surface i).chi < ∑ _ : Fin N.c, (2 : ℤ) :=
    Finset.sum_lt_sum (fun i _ => le i) ⟨b,Finset.mem_univ b,lt⟩
  rw [N.double_count h.faces h.links] at strict
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  have := N.chi_lower h.incidence terminal
  omega

theorem boundary_exact (h : N.Geometry) (terminal : N.sk.AllExact) (b : Fin N.c) :
    (N.surface b).AllExact :=
  (N.surface b).surface_exact (h.components b) (N.boundary_chi h terminal b)


theorem chi_eq (h : N.Geometry) (terminal : N.sk.AllExact) : N.chi = N.c := by
  have eq := N.double_count h.faces h.links
  simp only [N.boundary_chi h terminal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at eq
  omega

/-- With a boundary component treated as an extra row, every face
cycle is the sum of tetrahedral boundaries and component cycles. -/
theorem face_cycles (h : N.Geometry) (terminal : N.sk.AllExact) :
    LinearMap.ker N.sk.d₁.dualMap = LinearMap.range N.d₂.dualMap := by
  obtain ⟨v⟩ := h.incidence.vertex
  have a := N.sk.vertex_lower v
  have b := N.sk.vertexRank
  have c := N.sk.edgeRank
  have d := Submodule.finrank_mono (N.sk.allExact_iff.mp terminal)
  have e := Submodule.finrank_mono (N.complex h.incidence)
  have f : finrank Bit (LinearMap.range N.d₂) + finrank Bit (LinearMap.ker N.d₂) =
      N.sk.f := by
    simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using N.d₂.finrank_range_add_finrank_ker
  have g : N.t + N.c ≤ finrank Bit (LinearMap.range N.d₂) + 1 := by
    simpa only [Row,Fintype.card_sum,Fintype.card_fin] using rank_bound (N.joined h.incidence)
  have eq := N.chi_eq h terminal
  unfold chi Skeleton.chi at eq
  have dim : finrank Bit (LinearMap.range N.sk.d₁) = finrank Bit (LinearMap.ker N.d₂) := by
    omega
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    Submodule.eq_of_le_of_finrank_eq (N.complex h.incidence) dim]

/-- The only possible nonzero relation uses every row. -/
theorem relation_coefficients (h : N.Incidence)
    (φ : Dual Bit (Bits N.Row)) (cycle : N.d₂.dualMap φ = 0) (i j : N.Row) :
    φ (atom i) = φ (atom j) := by
  obtain ⟨r,paths⟩ := N.joined h
  exact (propagate N.d₂ cycle (paths i)).symm.trans (propagate N.d₂ cycle (paths j))

/-- In the actual incidence count the total relation does hold. -/
theorem relation_total (h : N.Faces) :
    N.d₂.dualMap (∑ j : N.Row, readBit j) = 0 := by
  apply (Pi.basisFun Bit (Fin N.sk.f)).ext
  intro i
  change (∑ j : N.Row, readBit j) (N.d₂ (atom i)) = 0
  rw [LinearMap.sum_apply]
  have entry (j : N.Row) : readBit j (N.d₂ (atom i)) =
      (↑((if i ∈ N.rows j then 1 else 0) : ℤ) : Bit) := by
    change N.d₂ (atom i) j = _
    rw [N.d₂_apply]
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  simp only [entry,← Int.cast_sum,h.two]
  simpa only [Int.cast_ofNat, one_add_one_eq_two] using ZModModule.add_self (1 : Bit)

/-- Ordinary three-boundaries are the transpose of the tetrahedral
part of the last coboundary. -/
def restrictTet : Bits N.Row →ₗ[Bit] Vec N.t :=
  LinearMap.pi fun i => readBit (Sum.inl i : N.Row)

def boundary₃ : Dual Bit (Vec N.t) →ₗ[Bit] Dual Bit (Vec N.sk.f) :=
  N.d₂.dualMap.comp N.restrictTet.dualMap

theorem top_cycles_zero (h : N.Incidence) (b : Fin N.c) :
    LinearMap.ker N.boundary₃ = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro φ zero
  have proj : N.restrictTet (atom (.inr b)) = 0 := by
    funext i
    change atom (Sum.inr b : N.Row) (.inl i) = 0
    simp [atom,Pi.basisFun_apply]
  have vanish : N.restrictTet.dualMap φ (atom (.inr b)) = 0 := by
    rw [LinearMap.dualMap_apply,proj, map_zero]
  have total := N.relative_zero h b _ zero vanish
  have surj : Function.Surjective N.restrictTet :=
    fun x => ⟨Sum.elim x (fun _ => 0), rfl⟩
  exact (LinearMap.dualMap_injective_iff.mpr surj) (total.trans (map_zero _).symm)

/-- In characteristic two the face-cycle space exceeds the ordinary
tetrahedral boundary space by exactly c−1 dimensions. -/
theorem second_betti (h : N.Geometry) (terminal : N.sk.AllExact) (b : Fin N.c) :
    finrank Bit (LinearMap.ker N.sk.d₁.dualMap) =
      finrank Bit (LinearMap.range N.boundary₃) + (N.c - 1) := by
  have rt := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp
    (N.top_cycles_zero h.incidence b))
  rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin] at rt
  rw [N.face_cycles h terminal,rt]
  have dim := N.d₂.dualMap.finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_fin] at dim
  have bound := N.augmented_kernel h.incidence
  let tot := ∑ j : N.Row, readBit j
  have nonzero : tot ≠ 0 := by
    intro h0
    have val : tot (atom (.inr b)) = 1 := by
      unfold tot
      rw [LinearMap.sum_apply]
      change ∑ j, atom (Sum.inr b : N.Row) j = 1
      simp [atom,Pi.basisFun_apply,Pi.single_apply]
    rw [h0] at val
    exact zero_ne_one val
  have lower : 0 < finrank Bit (LinearMap.ker N.d₂.dualMap) := by
    apply (Module.finrank_pos_iff_exists_ne_zero (R := Bit) (M := LinearMap.ker N.d₂.dualMap)).mpr
    exact ⟨⟨tot,LinearMap.mem_ker.mpr (N.relation_total h.faces)⟩,
      fun he => nonzero (congrArg Subtype.val he)⟩
  have pos := b.isLt
  omega

end Level

namespace Skeleton
variable (S : Skeleton)

/-- Transpose the stopping condition to the chain statement H₁ = 0. -/
theorem edge_cycles (tri : S.Triangles) (terminal : S.AllExact) :
    LinearMap.ker S.d₀.dualMap = LinearMap.range S.d₁.dualMap := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    le_antisymm (S.complex tri) (S.allExact_iff.mp terminal)]

/-- The finite information needed from cutting along the circle.
The two extra copies of the cut have one more vertex and one more edge
per original circle vertex than the uncut triangulation. -/
structure Cut where
  n : ℕ
  pieces : Fin n → Skeleton
  circle : ℕ
  sides : n ≤ 2
  surfaces : ∀ i, (pieces i).Surface
  boundary : ∀ i, (pieces i).HasBoundary
  vertices : (∑ i, ((pieces i).v : ℤ)) = S.v + (circle : ℤ)
  edges : (∑ i, ((pieces i).e : ℤ)) = S.e + (circle : ℤ)
  faces : (∑ i, ((pieces i).f : ℤ)) = S.f

/-- A cut of a characteristic-two component has precisely two
components, each of characteristic one. -/
theorem cut_count (eq : S.chi = 2) (C : S.Cut) :
    C.n = 2 ∧ ∀ i, (C.pieces i).chi = 1 := by
  have sum : ∑ i, (C.pieces i).chi = 2 := by
    unfold chi at eq ⊢
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, C.vertices,C.edges,C.faces]
    omega
  have le (i) := (C.pieces i).cut_surface_bound (C.surfaces i) (C.boundary i)
  have side := C.sides
  constructor
  · have bound : ∑ i, (C.pieces i).chi ≤ ∑ _ : Fin C.n, (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => le i)
    simp only [sum, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul, mul_one] at bound
    omega
  intro i
  apply (le i).eq_of_not_lt
  intro lt
  have strict : ∑ i, (C.pieces i).chi < ∑ _ : Fin C.n, (1 : ℤ) :=
    Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ i,lt⟩
  simp only [sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at strict
  omega

end Skeleton

theorem terminal_cut (N : Level) (h : N.Geometry) (terminal : N.sk.AllExact)
    (b : Fin N.c) (C : (N.surface b).Cut) :
    C.n = 2 ∧ ∀ i, (C.pieces i).chi = 1 :=
  (N.surface b).cut_count (N.boundary_chi h terminal b) C

end
end WeakSakuma.Terminal

end

section
/-! ## Filling -/

/-!
# Free contractions of loops

A filling keeps the two endpoints of each intermediate path together
while allowing the common endpoint to move.
-/

namespace WeakSakuma
open unitInterval
variable {X : Type*} [TopologicalSpace X]

def Fills (u : I → X) : Prop :=
  ∃ H : I × I → X, Continuous H ∧ (∀ t, H (0,t) = u t) ∧
    (∀ t, H (1,t) = H (1,0)) ∧ (∀ s, H (s,0) = H (s,1))

theorem Fills.map {u : I → X} (h : Fills u) {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (cf : Continuous f) : Fills (f ∘ u) := by
  obtain ⟨H,c,z,o,e⟩ := h
  exact ⟨f ∘ H, cf.comp c, fun t => congrArg f (z t), fun t => congrArg f (o t),
    fun s => congrArg f (e s)⟩

theorem Fills.of_homotopy {u v : I → X} (h : Fills u) (H : I × I → X)
    (c : Continuous H) (z : ∀ t, H (0,t) = u t) (o : ∀ t, H (1,t) = v t)
    (e : ∀ s, H (s,0) = H (s,1)) : Fills v := by
  obtain ⟨G,cG,zG,oG,eG⟩ := h
  let U : C(I, X) := ⟨u, by
    rw [← funext z]
    exact c.comp (continuous_const.prodMk continuous_id)⟩
  let V : C(I, X) := ⟨v, by
    rw [← funext o]
    exact c.comp (continuous_const.prodMk continuous_id)⟩
  let P (f : C(I, X)) := f 0 = f 1
  let A : ContinuousMap.HomotopyWith U V P :=
    { toFun := H, continuous_toFun := c, map_zero_left := z, map_one_left := o, prop' := e }
  let B : ContinuousMap.HomotopyWith U (ContinuousMap.const I (G (1,0))) P :=
    { toFun := G, continuous_toFun := cG, map_zero_left := zG, map_one_left := oG, prop' := eG }
  let F := A.symm.trans B
  exact ⟨F, F.continuous, F.map_zero_left,
    fun t => (F.map_one_left t).trans (F.map_one_left 0).symm, F.prop'⟩

open Set

theorem homotopic_of_square {x : X} (p q : Path x x) (F : I × I → X)
    (c : Continuous F) (z : ∀ t, F (0,t) = p t) (o : ∀ t, F (1,t) = q t)
    (a : ∀ s, F (s,0) = x) (b : ∀ s, F (s,1) = x) : Path.Homotopic p q := by
  refine ⟨{ toFun := F, continuous_toFun := c, map_zero_left := z, map_one_left := o,
            prop' := ?_ }⟩
  intro s t ht
  rcases ht with ht | ht
  · subst t
    exact (a s).trans p.source.symm
  · rw [Set.mem_singleton_iff] at ht
    subst t
    exact (b s).trans p.target.symm

/-- Push the initial edge of the filling square across to the other three
edges. Their images run along the moving basepoint, stay constant at its
far end, then retrace the same path. Shrinking that excursion fixes the
original basepoint throughout. -/
theorem fills_iff {x : X} (p : Path x x) : Fills p ↔ Path.Homotopic p (Path.refl x) := by
  constructor
  · rintro ⟨H,c,z,o,e⟩
    let r (t : I) : I := ⟨min 1 (min (3*t.val) (3*(1-t.val))), by
      exact ⟨le_min zero_le_one (le_min (by linarith [t.property.1])
        (by linarith [t.property.2])),min_le_left _ _⟩⟩
    let v (t : I) : I := ⟨max 0 (min 1 (3*t.val-1)), by
      exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
    have cr : Continuous r := by unfold r; fun_prop
    have cv : Continuous v := by unfold v; fun_prop
    have r0 : r 0 = 0 := by apply Subtype.ext; norm_num [r]
    have r1 : r 1 = 0 := by apply Subtype.ext; norm_num [r]
    have v0 : v 0 = 0 := by apply Subtype.ext; norm_num [v]
    have v1 : v 1 = 1 := by apply Subtype.ext; norm_num [v]
    have rim (t : I) : H (r t,v t) = H (r t,0) := by
      by_cases lo : 3*t.val ≤ 1
      · have hv : v t = 0 := Subtype.ext <| max_eq_left
          ((min_le_right _ _).trans (sub_nonpos.mpr lo))
        rw [hv]
      by_cases hi : 2 ≤ 3*t.val
      · have hv : v t = 1 := by
          apply Subtype.ext
          change max (0 : ℝ) (min 1 (3*t.val-1)) = 1
          rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3*t.val-1),max_eq_right zero_le_one]
        rw [hv,e]
      have hr : r t = 1 := Subtype.ext <| min_eq_left (le_min (by linarith) (by linarith))
      rw [hr,o (v t)]
    have a : H (0,0) = x := (z 0).trans p.source
    have b : H (0,1) = x := (z 1).trans p.target
    let q : Path x x :=
      ⟨⟨fun t => H (r t,0),c.comp (cr.prodMk continuous_const)⟩,
        by simpa only [r0] using a,by simpa only [r1] using a⟩
    have fixed (y s : I) : Icc.convexComb y y s = y :=
      le_antisymm (Icc.convexComb_le le_rfl s) (Icc.le_convexComb le_rfl s)
    refine Path.Homotopic.trans (homotopic_of_square p q
      (fun st => H (Icc.convexComb 0 (r st.2) st.1,
        Icc.convexComb st.2 (v st.2) st.1)) ?_ ?_ ?_ ?_ ?_)
      (homotopic_of_square q (Path.refl x)
        (fun st => H (Icc.convexComb (r st.2) 0 st.1,0)) ?_ ?_ ?_ ?_ ?_)
    · apply c.comp (f := fun st : I × I =>
        (Icc.convexComb 0 (r st.2) st.1, Icc.convexComb st.2 (v st.2) st.1))
      unfold Icc.convexComb
      fun_prop
    · intro t
      simpa only [Icc.convexComb_zero] using z t
    · intro t
      simpa only [Icc.convexComb_one, q, Path.coe_mk_mk] using rim t
    · intro s
      simpa only [r0,v0,fixed] using a
    · intro s
      simpa only [r1,v1,fixed] using b
    · apply c.comp (f := fun st : I × I => (Icc.convexComb (r st.2) 0 st.1,0))
      unfold Icc.convexComb
      fun_prop
    · intro t
      simp only [Icc.convexComb_zero]
      rfl
    · intro t
      change H (Icc.convexComb (r t) 0 1, 0) = x
      simpa only [Icc.convexComb_one] using a
    · intro s
      simpa only [r0,fixed] using a
    · intro s
      simpa only [r1,fixed] using a
  · rintro ⟨F⟩
    exact ⟨F,F.continuous_toFun,F.map_zero_left,
      fun t => (F.map_one_left t).trans (F.map_one_left 0).symm,
      fun s => (Path.Homotopy.source F s).trans (Path.Homotopy.target F s).symm⟩

end WeakSakuma

end

section
/-! ## Slope -/

/-!
# Canonical torus loops

The torus is parametrized by two copies of the reals modulo one.
The exterior map may have arbitrary target space.
-/
namespace WeakSakuma
noncomputable section
abbrev T := AddCircle (1:ℝ)
abbrev Tor := T × T
abbrev I := unitInterval

def modOne (x : ℝ) : T := x

theorem modOne_cont : Continuous modOne := AddCircle.continuous_mk' (1:ℝ)

@[simp] theorem modOne_zero : modOne 0 = 0 := AddCircle.coe_zero (1:ℝ)

@[simp] theorem modOne_integer (n : ℤ) : modOne n = 0 :=
  (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp⟩

theorem modOne_add (a b : ℝ) : modOne (a+b) = modOne a + modOne b :=
  AddCircle.coe_add _ _ _

theorem modOne_zmul (n : ℤ) (a : ℝ) : modOne (n*a) = n • modOne a := by
  rw [← zsmul_eq_mul]
  exact AddCircle.coe_zsmul _

def torusLoop (n m : ℤ) (t : I) : Tor := (modOne (n*t.val), modOne (m*t.val))

@[simp] theorem torusLoop_zero (n m : ℤ) : torusLoop n m 0 = (0,0) := by
  simp [torusLoop]

@[simp] theorem torusLoop_one (n m : ℤ) : torusLoop n m 1 = (0,0) := by
  simp [torusLoop]

theorem torusLoop_cont (n m : ℤ) : Continuous (torusLoop n m) :=
  (modOne_cont.comp (continuous_const.mul continuous_subtype_val)).prodMk
    (modOne_cont.comp (continuous_const.mul continuous_subtype_val))

def twist (m : ℤ) (s : T) : Tor := (s, m • s)

theorem twist_cont (m : ℤ) : Continuous (twist m) :=
  continuous_id.prodMk (continuous_id.const_smul m)

theorem torusLoop_unit (m : ℤ) (t : I) :
    torusLoop 1 m t = twist m (modOne t.val) := by
  simp [torusLoop,twist,modOne_zmul]

variable {X : Type*} [TopologicalSpace X] {f : Tor → X}

def canonical (cf : Continuous f) (n m : ℤ) : Path (f (0,0)) (f (0,0)) where
  toFun := f ∘ torusLoop n m
  continuous_toFun := cf.comp (torusLoop_cont n m)
  source' := by simp
  target' := by simp

def interp (a : I → ℝ) (n : ℤ) (z : I × I) :=
  (1-z.1.val) * a z.2 + z.1.val * (n*z.2.val)

theorem interp_cont {a : I → ℝ} (h : Continuous a) (n : ℤ) :
    Continuous (interp a n) := by unfold interp; fun_prop

theorem interp_closed {a : I → ℝ} {n : ℤ} (e : a 1 = a 0 + n) (s : I) :
    modOne (interp a n (s,0)) = modOne (interp a n (s,1)) := by
  have eq : interp a n (s,1) = interp a n (s,0) + n := by
    simp [interp,e]
    ring
  rw [eq,modOne_add,modOne_integer,add_zero]

def liftPair (a b : I → ℝ) (t : I) : Tor := (modOne (a t),modOne (b t))

def linearSeg (x : ℝ) (n : ℤ) : Path x (x+n) where
  toFun t := x + n * t.val
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def brokenSeg (n k : ℤ) : I → ℝ :=
  (linearSeg 0 n).trans (linearSeg (0+n) k)

theorem brokenSeg_cont (n k : ℤ) : Continuous (brokenSeg n k) :=
  ((linearSeg 0 n).trans (linearSeg (0+n) k)).continuous

theorem brokenSeg_diff (n k : ℤ) :
    brokenSeg n k 1 = brokenSeg n k 0 + ↑(n+k) := by
  simp [brokenSeg]

theorem canonical_concat (cf : Continuous f) (n m k l : ℤ) :
    (⇑((canonical cf n m).trans (canonical cf k l))) =
      f ∘ liftPair (brokenSeg n k) (brokenSeg m l) := by
  funext t
  simp only [Function.comp_apply, liftPair, brokenSeg, Path.trans_apply]
  split
  · simp [canonical,torusLoop,linearSeg]
  · simp [canonical,torusLoop,linearSeg,modOne_add]

end
end WeakSakuma

end

section
/-! ## Square -/

/-!
# The four sides of the square

The map starts at (1,1) and traverses each edge in one quarter of a turn.
Its domain is the additive circle of period one. The target carries the
maximum norm, so this parametrizes exactly its unit sphere.
-/

namespace WeakSakuma
open Set Metric
noncomputable section

def squareParam (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1/4 then (1-8*t,1)
  else if t ≤ 1/2 then (-1,3-8*t)
  else if t ≤ 3/4 then (8*t-5,-1)
  else (1,8*t-7)

theorem squareParam_cont : Continuous squareParam := by
  have c : Continuous (fun t : ℝ => if t ≤ 3/4 then (8*t-5,(-1 : ℝ))
      else (1,8*t-7)) := by
    refine continuous_if_le continuous_id continuous_const
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    intro x h
    change x = 3/4 at h
    norm_num [h]
  have b : Continuous (fun t : ℝ => if t ≤ 1/2 then ((-1 : ℝ),3-8*t)
      else if t ≤ 3/4 then (8*t-5,-1) else (1,8*t-7)) := by
    refine continuous_if_le continuous_id continuous_const
      (Continuous.continuousOn (by fun_prop)) c.continuousOn ?_
    intro x h
    change x = 1/2 at h
    norm_num [h]
  unfold squareParam
  refine continuous_if_le continuous_id continuous_const
    (Continuous.continuousOn (by fun_prop)) b.continuousOn ?_
  intro x h
  change x = 1/4 at h
  norm_num [h]

theorem squareParam_end : squareParam 0 = squareParam 1 := by
  norm_num [squareParam]

theorem squareParam_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    squareParam t ∈ sphere (0 : ℝ × ℝ) 1 := by
  rw [mem_sphere,dist_zero_right]
  rcases h with ⟨a,b⟩
  unfold squareParam
  split_ifs <;> simp only [Prod.norm_mk,Real.norm_eq_abs,abs_one,abs_neg] <;>
    first | exact max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)
          | exact max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)

set_option maxHeartbeats 600000 in
theorem squareParam_inj : InjOn squareParam (Ico (0 : ℝ) 1) := by
  rintro x ⟨x0,x1⟩ y ⟨y0,y1⟩ eq
  unfold squareParam at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> linarith

theorem squareParam_surj (p : sphere (0 : ℝ × ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, squareParam t = p.val := by
  rcases p with ⟨⟨x,y⟩,h⟩
  rw [mem_sphere,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hx := abs_le.mp (le_trans (le_max_left _ _) h.le)
  have hy := abs_le.mp (le_trans (le_max_right _ _) h.le)
  have side : x = 1 ∨ x = -1 ∨ y = 1 ∨ y = -1 := by
    rcases le_total |x| |y| with xy | yx
    · rw [max_eq_right xy] at h
      rcases le_total 0 y with pos|neg
      · exact Or.inr (Or.inr (Or.inl ((abs_of_nonneg pos).symm.trans h)))
      rw [abs_of_nonpos neg] at h
      exact Or.inr (Or.inr (Or.inr (by linarith)))
    rw [max_eq_left yx] at h
    rcases le_total 0 x with pos|neg
    · exact Or.inl ((abs_of_nonneg pos).symm.trans h)
    rw [abs_of_nonpos neg] at h
    exact Or.inr (Or.inl (by linarith))
  rcases side with h|h|h|h
  · refine ⟨(y+7)/8,⟨by linarith,by linarith⟩,?_⟩
    change squareParam _ = (x,y)
    unfold squareParam
    split_ifs <;> apply Prod.ext <;> dsimp <;> linarith
  · refine ⟨(3-y)/8,⟨by linarith,by linarith⟩,?_⟩
    change squareParam _ = (x,y)
    unfold squareParam
    split_ifs <;> apply Prod.ext <;> dsimp <;> linarith
  · refine ⟨(1-x)/8,⟨by linarith,by linarith⟩,?_⟩
    change squareParam _ = (x,y)
    unfold squareParam
    split_ifs <;> apply Prod.ext <;> dsimp <;> linarith
  · refine ⟨(x+5)/8,⟨by linarith,by linarith⟩,?_⟩
    change squareParam _ = (x,y)
    unfold squareParam
    split_ifs <;> apply Prod.ext <;> dsimp <;> linarith

def sqMap (s : AddCircle (1 : ℝ)) : sphere (0 : ℝ × ℝ) 1 :=
  ⟨AddCircle.liftIco 1 0 squareParam s, by
    obtain ⟨t,h,rfl⟩ := AddCircle.eq_coe_Ico s
    rw [AddCircle.liftIco_zero_coe_apply h]
    exact squareParam_mem ⟨h.1,h.2.le⟩⟩

theorem sqMap_val {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (sqMap t).val = squareParam t := by
  rcases h.2.eq_or_lt with e|lt
  · subst t
    have e : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period _
    rw [e,← squareParam_end]
    exact AddCircle.liftIco_zero_coe_apply (f := squareParam) (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  exact AddCircle.liftIco_zero_coe_apply (f := squareParam) (show t ∈ Ico 0 1 from ⟨h.1,lt⟩)

theorem sqMap_bijective : Function.Bijective sqMap := by
  constructor
  · intro s t eq
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico s
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico t
    have e := congrArg Subtype.val eq
    rw [sqMap_val ⟨hx.1,hx.2.le⟩,sqMap_val ⟨hy.1,hy.2.le⟩] at e
    rw [squareParam_inj hx hy e]
  · intro p
    obtain ⟨t,h,e⟩ := squareParam_surj p
    exact ⟨t,Subtype.ext ((sqMap_val h).trans e)⟩

/-- The counterclockwise piecewise linear parametrization of the unit square. -/
def square : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℝ × ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective sqMap sqMap_bijective)
    (show Continuous sqMap from (AddCircle.liftIco_zero_continuous squareParam_end
      squareParam_cont.continuousOn).subtype_mk _)

theorem square_apply {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (square t).val = squareParam t := sqMap_val h

end
end WeakSakuma

end

section
/-! ## Puncture -/

/-!
# Moving the point at infinity

Radial inversion about a finite point extends to the compactification
by exchanging the center with infinity. Only the norm is used.
-/

namespace WeakSakuma
open Set Filter Topology OnePoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Puncture

def invAt (p x : E) := (dist x p)⁻¹ ^ 2 • (x - p) + p

theorem dist_invAt (p x : E) : dist (invAt p x) p = (dist x p)⁻¹ := by
  rcases eq_or_ne x p with rfl | ne
  · simp [invAt]
  rw [invAt,dist_add_self_left,norm_smul_of_nonneg (sq_nonneg _),← dist_eq_norm,
    sq,mul_assoc,inv_mul_cancel₀ (dist_ne_zero.mpr ne),mul_one]

theorem invAt_twice {p x : E} (ne : x ≠ p) : invAt p (invAt p x) = x := by
  have sub : invAt p x - p = (dist x p)⁻¹ ^ 2 • (x - p) := add_sub_cancel_right _ _
  rw [invAt,dist_invAt,inv_inv,sub,smul_smul,← mul_pow,
    mul_inv_cancel₀ (dist_ne_zero.mpr ne),one_pow,one_smul,sub_add_cancel]

open scoped Classical in
def swap (p : E) (z : OnePoint E) : OnePoint E :=
  z.elim (↑p) fun x => if x = p then ∞ else ↑(invAt p x)

theorem swap_self (p : E) : swap p p = ∞ := by simp [swap]

theorem swap_of_ne {p x : E} (h : x ≠ p) : swap p x = ↑(invAt p x) := by
  simp [swap,h]

theorem swap_twice (p : E) : Function.Involutive (swap p) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact swap_self p
  | coe x =>
    rcases eq_or_ne x p with rfl | ne
    · rw [swap_self]; rfl
    have n : invAt p x ≠ p := dist_ne_zero.mp (by
      rw [dist_invAt]
      exact inv_ne_zero (dist_ne_zero.mpr ne))
    rw [swap_of_ne ne,swap_of_ne n,invAt_twice ne]

theorem invAt_pole (p : E) : Tendsto (invAt p) (𝓝[≠] p) (cocompact E) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop p
  simp only [dist_invAt]
  have pos : Tendsto (dist · p) (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_iff_dist_tendsto_zero.mp (tendsto_nhdsWithin_of_tendsto_nhds
        (f := id) tendsto_id)
    · exact eventually_mem_nhdsWithin.mono fun x hx => dist_pos.mpr hx
  exact pos.inv_tendsto_nhdsGT_zero

theorem cont_finite (p : E) (x : E) : ContinuousAt (fun y : E => swap p y) x := by
  rcases eq_or_ne x p with rfl | ne
  · rw [← continuousWithinAt_compl_self,ContinuousWithinAt,swap_self]
    have limit := OnePoint.tendsto_coe_infty (X := E)
    rw [coclosedCompact_eq_cocompact] at limit
    apply (limit.comp (invAt_pole x)).congr'
    exact eventually_mem_nhdsWithin.mono fun _ h => (swap_of_ne h).symm
  have c : ContinuousAt (invAt p) x :=
    (((continuousAt_id.dist continuousAt_const).inv₀ (dist_ne_zero.mpr ne)).pow 2
      |>.smul (continuousAt_id.sub continuousAt_const)).add continuousAt_const
  apply (OnePoint.continuous_coe.continuousAt.comp c).congr_of_eventuallyEq
  exact (eventually_ne_nhds ne).mono fun _ h => swap_of_ne h

variable [FiniteDimensional ℝ E]

theorem cont (p : E) : Continuous (swap p) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  refine ⟨?_,continuous_iff_continuousAt.mpr (cont_finite p)⟩
  have limit : Tendsto (invAt p) (cocompact E) (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_invAt]
    exact (tendsto_dist_right_cocompact_atTop p).inv_tendsto_atTop
  apply (OnePoint.continuous_coe.continuousAt.tendsto.comp limit).congr'
  have h : ∀ᶠ x in cocompact E, x ≠ p := (isCompact_singleton (x := p)).compl_mem_cocompact
  exact h.mono fun x hx => (swap_of_ne hx).symm

def involution (p : E) : OnePoint E ≃ₜ OnePoint E where
  toFun := swap p
  invFun := swap p
  left_inv := swap_twice p
  right_inv := swap_twice p
  continuous_toFun := cont p
  continuous_invFun := cont p

end Puncture

open Puncture in
/-- The complement of any finite point in the one-point compactification
of a finite-dimensional real normed space is another copy of the space. -/
def puncture [FiniteDimensional ℝ E] (p : E) :
    ↥({(p : OnePoint E)}ᶜ : Set (OnePoint E)) ≃ₜ E := by
  let h := involution p
  have eq : h p = ∞ := swap_self p
  refine (h.subtype (q := fun z => z ∈ range (@OnePoint.some E)) ?_).trans
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm
  intro z
  rw [← OnePoint.compl_infty,← eq]
  exact not_congr h.injective.eq_iff.symm

end
end WeakSakuma

end

section
/-! ## Radial -/

/-!
# Retraction of a punctured square tube

Use the maximum norm on the product of two real lines. In the punctured
tube normalize the second coordinate, and away from the tube keep each
point fixed. Compactness of the closed tube supplies the inverse chart.
The overlap of the two closed pieces is exactly the square boundary.
-/
namespace WeakSakuma.Radial
open Set Function Topology
noncomputable section

abbrev Domain := AddCircle (1 : ℝ) × (ℝ × ℝ)
def Tube : Set Domain := {p | ‖p.2‖ ≤ 1}
def OpenTube : Set Domain := {p | ‖p.2‖ < 1}

variable {X : Type*}

def core (F : Domain → X) : Set X := F '' {p | p.2 = 0}
def exterior (F : Domain → X) : Set X := (F '' OpenTube)ᶜ

theorem compact_tube : IsCompact Tube := by
  have eq : Tube = (univ : Set (AddCircle (1 : ℝ))) ×ˢ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    ext p
    simp [Tube, Metric.mem_closedBall]
  rw [eq]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem mem_compl_core {F : Domain → X} (hi : Set.InjOn F Tube)
    {p : Domain} (pos : 0 < ‖p.2‖) (le : ‖p.2‖ ≤ 1) : F p ∈ (core F)ᶜ := by
  rintro ⟨q,hq,eq⟩
  change q.2 = 0 at hq
  have hqt : q ∈ Tube := by simp [Tube,hq]
  exact norm_pos_iff.mp pos (by rw [hi le hqt eq.symm, hq])

theorem mem_exterior {F : Domain → X} (hi : Set.InjOn F Tube)
    {p : Domain} (unit : ‖p.2‖ = 1) : F p ∈ exterior F := by
  rintro ⟨q,hq,eq⟩
  change ‖q.2‖ < 1 at hq
  exact hq.ne (by rw [hi hq.le unit.le eq, unit])

theorem exterior_subset (F : Domain → X) : exterior F ⊆ (core F)ᶜ := by
  rintro x hx ⟨p,hp,rfl⟩
  change p.2 = 0 at hp
  exact hx ⟨p,by simp [OpenTube,hp],rfl⟩

def project (p : Domain) : Domain := (p.1, ‖p.2‖⁻¹ • p.2)

theorem project_unit {p : Domain} (hp : 0 < ‖p.2‖) : ‖(project p).2‖ = 1 := by
  simp only [project, norm_smul_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

theorem project_fixed {p : Domain} (unit : ‖p.2‖ = 1) : project p = p := by
  simp [project,unit]

variable [TopologicalSpace X] [T2Space X]

theorem exists_retraction (F : Domain → X) (hc : Continuous F) (hi : Set.InjOn F Tube)
    (ho : IsOpen (F '' OpenTube)) :
    ∃ r : ↥((core F)ᶜ) → exterior F, Continuous r ∧
      (∀ x : ↥((core F)ᶜ), x.val ∈ exterior F → (r x).val = x.val) ∧
      ∀ p : Domain, 0 < ‖p.2‖ → ‖p.2‖ ≤ 1 → ∀ h : F p ∈ (core F)ᶜ,
        (r ⟨F p,h⟩).val = F (p.1,‖p.2‖⁻¹ • p.2) := by
  classical
  letI : CompactSpace Tube := isCompact_iff_compactSpace.mp compact_tube
  letI : Nonempty Tube := ⟨⟨(0,0), by simp [Tube]⟩⟩
  let G : Tube → X := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := hc.comp continuous_subtype_val
  have emb := cg.isClosedEmbedding inj
  let U : Set ↥((core F)ᶜ) := Subtype.val ⁻¹' (F '' Tube)
  let E : Set ↥((core F)ᶜ) := Subtype.val ⁻¹' exterior F
  have cu : IsClosed U := (compact_tube.image hc).isClosed.preimage continuous_subtype_val
  have ce : IsClosed E := ho.isClosed_compl.preimage continuous_subtype_val
  have cover : U ∪ E = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ F '' OpenTube
    · obtain ⟨p,hp,eq⟩ := hx
      exact Or.inl ⟨p, (show ‖p.2‖ < 1 from hp).le,eq⟩
    exact Or.inr hx
  let g : ↥((core F)ᶜ) → Tube := fun x => invFun G x.val
  have back (x : ↥((core F)ᶜ)) (hx : x ∈ U) : G (g x) = x.val := by
    obtain ⟨p,hp,eq⟩ := hx
    have ep : G ⟨p,hp⟩ = x.val := eq
    change G (invFun G x.val) = x.val
    rw [← ep, leftInverse_invFun inj _]
  have cginv : ContinuousOn g U := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact continuous_subtype_val.continuousOn.congr (fun x hx => back x hx)
  let f : ↥((core F)ᶜ) → Domain := fun x => (g x).val
  have cf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn cginv
  have pos (x : ↥((core F)ᶜ)) (hx : x ∈ U) : 0 < ‖(f x).2‖ :=
    norm_pos_iff.mpr (fun zero => x.property ⟨f x,zero,back x hx⟩)
  have cp : ContinuousOn (fun x => F (project (f x))) U :=
    hc.comp_continuousOn (cf.fst.prodMk
      ((cf.snd.norm.inv₀ (fun x hx => (pos x hx).ne')).smul cf.snd))
  let r : ↥((core F)ᶜ) → X := fun x => if x ∈ U then F (project (f x)) else x.val
  have outside (x : ↥((core F)ᶜ)) (hx : x ∈ E) : r x = x.val := by
    by_cases mem : x ∈ U
    · have unit : ‖(f x).2‖ = 1 :=
        le_antisymm (g x).property (le_of_not_gt fun lt => hx ⟨f x,lt,back x mem⟩)
      simp only [r, if_pos mem, project_fixed unit]
      exact back x mem
    exact if_neg mem
  have image (x) : r x ∈ exterior F := by
    by_cases mem : x ∈ U
    · simp only [r,if_pos mem]
      exact mem_exterior hi (project_unit (pos x mem))
    have hx := (show x ∈ U ∪ E by rw [cover]; trivial).resolve_left mem
    rw [outside x hx]
    exact hx
  have cr : Continuous r := by
    apply continuousOn_univ.mp
    rw [← cover]
    exact (cp.congr (g := r) (fun _ hx => if_pos hx)).union_of_isClosed
      (continuous_subtype_val.continuousOn.congr outside) cu ce
  refine ⟨fun x => ⟨r x,image x⟩,cr.subtype_mk _,outside,?_⟩
  intro p _ le h
  let x : ↥((core F)ᶜ) := ⟨F p,h⟩
  have mem : x ∈ U := ⟨p,le,rfl⟩
  have e : f x = p := congrArg Subtype.val (leftInverse_invFun inj (⟨p,le⟩ : Tube))
  change r x = F (project p)
  rw [show r x = F (project (f x)) from if_pos mem,e]

end
end WeakSakuma.Radial

end

section
/-! ## ComplexDisk -/

/-!
# The annulus construction on the standard closed unit disk

Polar coordinates identify the cone on the parameter circle with the
complex unit disk. A proper embedding of the latter spanning the given
slope therefore yields an embedding of the same disk spanning the core.
-/

namespace WeakSakuma
open Set Topology
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

abbrev StandardDisk := ↥(Metric.closedBall (0 : ℂ) 1)

def angleMap : 𝕋₁ ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def diskPoint (p : 𝕋₁ × I) : StandardDisk :=
  ⟨(1-p.2.val) • (angleMap p.1 : ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,
      norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),Circle.norm_coe,mul_one]
    exact sub_le_self _ p.2.property.1⟩

def diskBoundary (s : 𝕋₁) := diskPoint (s,0)

@[simp] theorem diskBoundary_coe (s : 𝕋₁) :
    (diskBoundary s).val = (AddCircle.homeomorphCircle one_ne_zero s : ℂ) := by
  simp [diskBoundary,diskPoint,angleMap]

@[simp] theorem diskPoint_norm (p : 𝕋₁ × I) : ‖(diskPoint p).val‖ = 1-p.2.val := by
  exact (norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2) (angleMap p.1 : ℂ)).trans
    (by rw [Circle.norm_coe,mul_one])

theorem diskPoint_spans : IsSpanningDisk diskBoundary diskPoint := by
  have c : Continuous (fun p : 𝕋₁ × I => (angleMap p.1 : ℂ)) :=
    continuous_subtype_val.comp (angleMap.continuous.comp continuous_fst)
  refine ⟨((continuous_const.sub continuous_snd.subtype_val).smul c).subtype_mk _,
    fun _ => rfl,?_⟩
  intro p q
  constructor
  · intro eq
    have same : p.2 = q.2 := by
      apply Subtype.ext
      have he := congrArg (fun z : StandardDisk => ‖z.val‖) eq
      simp only [diskPoint_norm] at he
      linarith
    by_cases h : q.2 = 1
    · exact Or.inr ⟨same.trans h,h⟩
    have nz : 1 - q.2.val ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e.symm))
    have val := congrArg Subtype.val eq
    change (1-p.2.val) • (angleMap p.1 : ℂ) = (1-q.2.val) • (angleMap q.1 : ℂ) at val
    rw [same] at val
    exact Or.inl (Prod.ext (angleMap.injective (Circle.ext (smul_right_injective ℂ nz val))) same)
  rintro (rfl | ⟨a,b⟩)
  · rfl
  apply Subtype.ext
  simp [diskPoint,a,b]

theorem diskPoint_surjective : Function.Surjective diskPoint := by
  intro z
  by_cases e : z.val = 0
  · refine ⟨(0,1),Subtype.ext ?_⟩
    simp [diskPoint,e]
  have nz := norm_ne_zero_iff.mpr e
  have le : ‖z.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  let u : Circle := ⟨‖z.val‖⁻¹ • z.val,by
    change ‖z.val‖⁻¹ • z.val ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ nz]⟩
  let r : I := ⟨1-‖z.val‖,sub_nonneg.mpr le,sub_le_self _ (norm_nonneg _)⟩
  refine ⟨(angleMap.symm u,r),Subtype.ext ?_⟩
  change (1-(1-‖z.val‖)) • (angleMap (angleMap.symm u) : ℂ) = z.val
  rw [angleMap.apply_symm_apply,sub_sub_cancel]
  exact smul_inv_smul₀ nz z.val

theorem coneDisk_homeomorph :
    ∃ h : ConeDisk ≃ₜ StandardDisk, ∀ p, h (Quotient.mk capSetoid p) = diskPoint p := by
  obtain ⟨g,emb,eq⟩ := diskPoint_spans.embedding
  have surj : Function.Surjective g := by
    intro z
    obtain ⟨p,rfl⟩ := diskPoint_surjective z
    exact ⟨_,eq p⟩
  let e : ConeDisk ≃ StandardDisk := Equiv.ofBijective g ⟨emb.injective,surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) emb.continuous,eq⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem IsSpanningDisk.standard_disk {C : 𝕋₁ → X} {D : 𝕋₁ × I → X}
    (hd : IsSpanningDisk C D) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧
      (∀ s, f (diskBoundary s) = C s) ∧ range f = range D := by
  obtain ⟨h,eq⟩ := coneDisk_homeomorph
  obtain ⟨g,emb,eg⟩ := hd.embedding
  refine ⟨g ∘ h.symm,emb.comp h.symm.isClosedEmbedding,?_,?_⟩
  · intro s
    rw [Function.comp_apply,diskBoundary,← eq,h.symm_apply_apply,eg,hd.2.1]
  rw [h.symm.surjective.range_comp]
  exact (Quotient.mk_surjective (s := capSetoid)).range_comp g |>.symm.trans
    (congrArg Set.range (funext eg))

theorem standard_core_disk (F : 𝕋₁ × (ℝ × ℝ) → X)
    (b : 𝕋₁ → ℝ × ℝ) (m : ℤ)
    (cf : ContinuousOn F tubeBlock) (inj : InjOn F tubeBlock)
    (cb : Continuous b) (hb : ∀ s, ‖b s‖ = 1)
    {D : StandardDisk → X} (hd : IsEmbedding D)
    (bd : ∀ s, D (diskBoundary s) = F (s,b (m • s)))
    (out : ∀ z : StandardDisk, ‖z.val‖ < 1 → D z ∉ F '' tubeBlock) :
    ∃ E : StandardDisk → X, IsClosedEmbedding E ∧
      (∀ s, E (diskBoundary s) = F (s,0)) ∧ range E = range (annulus F b m) ∪ range D := by
  have cap : IsSpanningDisk (fun s => F (s,b (m • s))) (D ∘ diskPoint) := by
    refine ⟨hd.continuous.comp diskPoint_spans.1,bd,?_⟩
    exact fun p q => hd.injective.eq_iff.trans (diskPoint_spans.2.2 p q)
  have proper (s : 𝕋₁) (r : I) (hr : r ≠ 0) : (D ∘ diskPoint) (s,r) ∉ F '' tubeBlock := by
    apply out
    rw [diskPoint_norm]
    exact sub_lt_self _ (r.property.1.lt_of_ne (fun h => hr (Subtype.ext h.symm)))
  obtain ⟨G,hG,rG⟩ := core_disk F b m cf inj cb hb cap proper
  obtain ⟨E,hE,cE,rE⟩ := hG.standard_disk
  exact ⟨E,hE,cE,by rw [rE,rG,diskPoint_surjective.range_comp]⟩

end
end WeakSakuma

end

section
/-! ## ImageTower -/

/-!
# The tower of compact images

At each step take the image of the lifted disk as the new base. This makes
the termination argument independent of regular neighborhood existence.
We then transfer the final obstruction to any strong deformation retract
neighborhood, by restricting its covers.
-/

namespace WeakSakuma.Tower
open Set Function Topology unitInterval
noncomputable section

variable {D : Type*} [TopologicalSpace D] {A B : Stage D}

/-- Trim a stage to the image of the map. -/
def imageStage (A : Stage D) : Stage D where
  X := range A.f
  f := rangeFactorization A.f
  cf := A.cf.rangeFactorization

def Full (A : Stage D) : Prop := Surjective A.f

theorem imageStage_full (A : Stage D) : Full (imageStage A) :=
  rangeFactorization_surjective

theorem Full.compact [CompactSpace D] (h : Full A) : CompactSpace A.X :=
  ⟨(range_eq_univ.mpr h) ▸ (isCompact_range A.cf)⟩

theorem Full.deforms (h : Full A) : Deforms A :=
  ⟨⟨Prod.snd,continuous_snd⟩,fun x => h x,fun _ => rfl⟩

theorem trim_image (S : Stage D) (p : ConnectedCover S.X) : Trimmable Full S p := by
  intro g cg _
  let T : Stage D := { X := p.E, f := g, cf := cg }
  exact ⟨imageStage T,imageStage_full T,Subtype.val,continuous_subtype_val,Subtype.val_injective,rfl⟩

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W]

def Charts.restrict (c : Charts A n V W) : Charts (imageStage A) n V W where
  cell := c.cell
  convex := c.convex
  chart := c.chart
  cont := c.cont
  cover := c.cover
  coord := c.coord ∘ Subtype.val
  inj := c.inj.comp Subtype.val_injective
  affine := c.affine

section LastImage

variable [CompactSpace D] [ContractibleSpace D] [ContinuousAdd V] [ContinuousSMul ℝ V]

theorem last_image_rule (c : Charts A n V W)
    (rule : ∀ S : Stage D, ConnectedCover S.X → Prop) :
    ∃ (B : Stage D) (m : ℕ), Chain (Move Full rule) (imageStage A) B m ∧
      Full B ∧ m ≤ n^2 ∧ ∀ p, ¬ rule B p :=
  last_stage c.restrict Full rule (imageStage_full A) (fun _ h => h.deforms)
    (fun S _ p _ => trim_image S p)

/-- No connected covering with more than one sheet remains on the
terminal compact image. Arbitrary sheet numbers are allowed here. -/
theorem last_image (c : Charts A n V W) :
    ∃ (B : Stage D) (m : ℕ), Chain (Move Full (fun _ _ => True)) (imageStage A) B m ∧
      Full B ∧ m ≤ n^2 ∧ IsEmpty (ConnectedCover B.X) := by
  obtain ⟨B,m,t,hb,bd,done⟩ := last_image_rule c (fun _ _ => True)
  exact ⟨B,m,t,hb,bd,⟨fun p => done p trivial⟩⟩

/-- A tower built using only double covers need only rule out double covers. -/
theorem last_double_image (c : Charts A n V W) :
    ∃ (B : Stage D) (m : ℕ),
      Chain (Move Full (fun _ p => p.Two)) (imageStage A) B m ∧ Full B ∧
      m ≤ n^2 ∧ ∀ p : ConnectedCover B.X, ¬ p.Two :=
  last_image_rule c (fun _ p => p.Two)

end LastImage

section Neighborhood

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A copy of X in Y onto which Y strongly deformation retracts. -/
structure Thickening (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  i : X → Y
  emb : IsEmbedding i
  H : C(I × Y,Y)
  start : ∀ y, H (0,y) = y
  finish : ∀ y, H (1,y) ∈ range i
  fixed : ∀ t x, H (t,i x) = i x

namespace Thickening
variable (a : Thickening X Y) (p : ConnectedCover Y)

/-- Lift the retraction through the projection starting at the identity
upstairs. The endpoint maps onto the entire preimage of the retract.
On each fiber it is injective, by uniqueness of lifts run backwards. -/
theorem lift_retraction :
    ∃ r : p.E → (p.q ⁻¹' range a.i), Continuous r ∧ Surjective r ∧
      (∀ e, p.q (r e).val = a.H (1,p.q e)) ∧
      ∀ e f, p.q e = p.q f → r e = r f → e = f := by
  let F : C(I × p.E,Y) := ⟨fun z => a.H (z.1,p.q z.2),
    a.H.continuous.comp (continuous_fst.prodMk (p.cov.continuous.comp continuous_snd))⟩
  let b := ContinuousMap.id p.E
  have z : ∀ e, F (0,e) = p.q (b e) := fun e => a.start (p.q e)
  let G := p.cov.liftHomotopy F b z
  have lift (t : I) (e : p.E) : p.q (G (t,e)) = a.H (t,p.q e) :=
    congrFun (p.cov.liftHomotopy_lifts F b z) (t,e)
  have zero (e : p.E) : G (0,e) = e := p.cov.liftHomotopy_zero F b z e
  have cont (e : p.E) : Continuous (fun t => G (t,e)) :=
    G.continuous.comp (continuous_id.prodMk continuous_const)
  let r : p.E → (p.q ⁻¹' range a.i) := fun e => ⟨G (1,e),
    show p.q (G (1,e)) ∈ range a.i from (lift _ _).symm ▸ (a.finish _)⟩
  refine ⟨r,(G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _,
    ?_,lift 1,?_⟩
  · rintro ⟨e,x,hx⟩
    have he (t : I) : p.q (G (t,e)) = p.q e := by
      rw [lift, ← hx,a.fixed]
    refine ⟨e,Subtype.ext ?_⟩
    exact (p.cov.const_of_comp (cont e) (fun t u => (he t).trans (he u).symm)
      1 0).trans (zero e)
  · intro e f h he
    have eq := p.cov.eq_of_comp_eq (cont e) (cont f)
      (funext fun t => (lift t e).trans (by rw [h]; exact (lift t f).symm))
      1 (congrArg Subtype.val he)
    exact (zero e).symm.trans ((congrFun eq 0).trans (zero f))

theorem connected_preimage : ConnectedSpace (p.q ⁻¹' range a.i) := by
  obtain ⟨_,c,h,_⟩ := a.lift_retraction p
  exact h.connectedSpace c

theorem multi_preimage : ¬ Injective ((range a.i).restrictPreimage p.q) := by
  obtain ⟨r,_,_,lift,inj⟩ := a.lift_retraction p
  intro h
  apply p.multi
  intro e f eq
  apply inj _ _ eq
  apply h
  apply Subtype.ext
  change p.q (r e).val = p.q (r f).val
  rw [lift,lift,eq]

/-- Pull the connected cover back to the retract. -/
def pull : ConnectedCover X where
  E := p.q ⁻¹' range a.i
  conn := a.connected_preimage p
  q := a.emb.toHomeomorph.symm ∘ (range a.i).restrictPreimage p.q
  cov := (p.cov.restrictPreimage _).homeomorph_comp _
  onto := a.emb.toHomeomorph.symm.surjective.comp (restrictPreimage_surjective _ p.onto)
  multi := fun h => a.multi_preimage p (fun _ _ eq => h (congrArg a.emb.toHomeomorph.symm eq))

theorem pull_two (h : p.Two) : (a.pull p).Two := by
  intro x
  obtain ⟨u,v,ne,hu,hv,all⟩ := h (a.i x)
  let u' : (p.q ⁻¹' range a.i) := ⟨u,x,hu.symm⟩
  let v' : (p.q ⁻¹' range a.i) := ⟨v,x,hv.symm⟩
  have iff (w : (p.q ⁻¹' range a.i)) : (a.pull p).q w = x ↔ p.q w.val = a.i x := by
    change a.emb.toHomeomorph.symm ((range a.i).restrictPreimage p.q w) = x ↔ _
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext_iff
  refine ⟨u',v',fun eq => ne (congrArg Subtype.val eq),(iff _).mpr hu,(iff _).mpr hv,?_⟩
  intro w hw
  exact (all w.val ((iff _).mp hw)).imp Subtype.ext Subtype.ext

end Thickening
end Neighborhood

/-- The double-cover tower can always be run on the compact images,
independently of choices of neighborhoods. Every strong deformation
retract neighborhood of the top image also has no connected double cover. -/
theorem last_double_neighborhood [CompactSpace D] [ContractibleSpace D] [ContinuousAdd V]
    [ContinuousSMul ℝ V] (c : Charts A n V W) :
    ∃ (B : Stage D) (m : ℕ),
      Chain (Move Full (fun _ p => p.Two)) (imageStage A) B m ∧ Full B ∧
      m ≤ n^2 ∧ (∀ p : ConnectedCover B.X, ¬ p.Two) ∧
      ∀ (Y : Type) [TopologicalSpace Y], Thickening B.X Y →
        ∀ p : ConnectedCover Y, ¬ p.Two := by
  obtain ⟨B,m,t,hb,bd,done⟩ := last_double_image c
  exact ⟨B,m,t,hb,bd,done,fun _ _ a p h => done (a.pull p) (a.pull_two p h)⟩

end
end WeakSakuma.Tower

end

section
/-! ## BitCover -/

/-!
# Double covers from bits on chart overlaps

The cocycle prescribes a translation between the two sheet labels on
each overlap. If no connected double cover exists, the resulting cover
splits. Each half of the splitting selects one label on each chart.
-/

namespace WeakSakuma
open Set Topology Terminal
noncomputable section

variable {X ι : Type} [TopologicalSpace X]

namespace BitCover

local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

variable (Z : FiberBundleCore ι X Bit)

theorem haus [T2Space X] : T2Space Z.TotalSpace := by
  have cover : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  constructor
  intro x y ne
  by_cases h : Z.proj x = Z.proj y
  · exact cover.isSeparatedMap x y h ne
  obtain ⟨U,V,u,v,hx,hy,d⟩ := t2_separation h
  exact ⟨_,_,u.preimage cover.continuous,v.preimage cover.continuous,hx,hy,
    disjoint_left.mpr (fun _ h₁ h₂ => disjoint_left.mp d h₁ h₂)⟩

theorem two (x : X) :
    ∃ u v, u ≠ v ∧ Z.proj u = x ∧ Z.proj v = x ∧ ∀ y, Z.proj y = x → y = u ∨ y = v := by
  refine ⟨⟨x,(0 : Bit)⟩,⟨x,(1 : Bit)⟩,?_,rfl,rfl,?_⟩
  · intro h
    exact zero_ne_one (α := Bit) (Bundle.TotalSpace.mk_inj (F := Bit) (E := Z.Fiber) (b := x) |>.mp h)
  rintro ⟨y,b⟩ rfl
  have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  exact (bits b).imp Bundle.TotalSpace.mk_inj.mpr Bundle.TotalSpace.mk_inj.mpr

/-- A nontrivial clopen partition of the total space. -/
theorem split [T2Space X] [ConnectedSpace X]
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ S : Set Z.TotalSpace, IsClopen S ∧ S.Nonempty ∧ Sᶜ.Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  suffices h : ¬ PreconnectedSpace Z.TotalSpace by
    rw [preconnectedSpace_iff_clopen] at h
    push Not at h
    obtain ⟨s,hs,np,nc⟩ := h
    exact ⟨s,hs,np,Set.nonempty_compl.mpr nc⟩
  intro h
  letI : ConnectedSpace Z.TotalSpace := ⟨⟨⟨x,(0 : Bit)⟩⟩⟩
  letI : T2Space Z.TotalSpace := haus Z
  let p : Tower.ConnectedCover X :=
    { E := Z.TotalSpace
      q := Z.proj
      cov := FiberBundle.isCoveringMap
      onto := fun y => ⟨⟨y,(0 : Bit)⟩,rfl⟩
      multi := by
        obtain ⟨u,v,ne,hu,hv,_⟩ := two Z x
        exact fun inj => ne (inj (hu.trans hv.symm)) }
  exact stop p (two Z)

def sheet (i : ι) (b : Bit) (x : X) : Z.TotalSpace :=
  ⟨x, Z.coordChange i (Z.indexAt x) x b⟩

theorem sheet_preconnected (i : ι) (b : Bit) (conn : IsPreconnected (Z.baseSet i)) :
    IsPreconnected (sheet Z i b '' Z.baseSet i) := by
  apply conn.image
  have c : Continuous (fun x : X => (x,b)) := continuous_id.prodMk continuous_const
  exact (Z.localTriv i).toOpenPartialHomeomorph.symm.continuousOn.comp c.continuousOn
    (fun x hx => (Z.mem_localTriv_target i (x,b)).mpr hx)

theorem in_sheet {i : ι} {x : X} (hx : x ∈ Z.baseSet i)
    (v : Bit) : ∃ b : Bit, sheet Z i b x = ⟨x,v⟩ := by
  refine ⟨Z.coordChange (Z.indexAt x) i x v,Bundle.TotalSpace.mk_inj.mpr ?_⟩
  have h := Z.mem_baseSet_at x
  exact (Z.coordChange_comp _ _ _ x ⟨⟨h,hx⟩,h⟩ v).trans (Z.coordChange_self _ x h v)

/-- A clopen subset which meets a sheet contains that sheet. -/
theorem whole (conn : ∀ i, IsPreconnected (Z.baseSet i))
    {S : Set Z.TotalSpace} (cl : IsClopen S) {i : ι} {x : X} (hx : x ∈ Z.baseSet i)
    {b : Bit} (hit : sheet Z i b x ∈ S) : ∀ y ∈ Z.baseSet i, sheet Z i b y ∈ S := by
  have sub := (sheet_preconnected Z i b (conn i)).subset_isClopen cl
    ⟨_,⟨x,hx,rfl⟩,hit⟩
  exact fun y hy => sub ⟨y,hy,rfl⟩

/-- Every nonempty clopen part meets each fiber. The image is closed
because a chart missing it at one point must miss it everywhere. -/
theorem projects [ConnectedSpace X] (conn : ∀ i, IsPreconnected (Z.baseSet i))
    {S : Set Z.TotalSpace} (cl : IsClopen S) (pos : S.Nonempty) : Z.proj '' S = univ := by
  apply IsClopen.eq_univ _ (pos.image _)
  refine ⟨isOpen_compl_iff.mp ?_,Z.isOpenMap_proj S cl.isOpen⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let i := Z.indexAt x
  have hi : x ∈ Z.baseSet i := Z.mem_baseSet_at x
  refine ⟨Z.baseSet i,?_,Z.isOpen_baseSet i,hi⟩
  rintro y hy ⟨⟨u,v⟩,hv,rfl⟩
  obtain ⟨b,eq⟩ := in_sheet Z hy v
  exact hx ⟨_,whole Z conn cl hy (b := b) (eq.symm ▸ hv) x hi,rfl⟩

theorem meets [ConnectedSpace X] (conn : ∀ i, IsPreconnected (Z.baseSet i))
    {S : Set Z.TotalSpace} (cl : IsClopen S) (pos : S.Nonempty)
    {i : ι} {x : X} (hx : x ∈ Z.baseSet i) : ∃ b : Bit, sheet Z i b x ∈ S := by
  have all : x ∈ Z.proj '' S := (projects Z conn cl pos).symm ▸ mem_univ x
  obtain ⟨⟨y,v⟩,hv,rfl⟩ := all
  obtain ⟨b,eq⟩ := in_sheet Z hx v
  exact ⟨b,eq.symm ▸ hv⟩

theorem labels [T2Space X] [ConnectedSpace X]
    (conn : ∀ i, IsPreconnected (Z.baseSet i)) (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ b : ι → Bit, ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j,
      Z.coordChange i j x (b i) = b j := by
  obtain ⟨S,cl,pos,neg⟩ := split Z stop
  have choose_label (i : ι) : ∃ b : Bit, ∀ x ∈ Z.baseSet i, sheet Z i b x ∈ S := by
    by_cases hi : (Z.baseSet i).Nonempty
    · obtain ⟨x,hx⟩ := hi
      obtain ⟨b,hb⟩ := meets Z conn cl pos hx
      exact ⟨b,whole Z conn cl hx hb⟩
    exact ⟨0,fun x hx => (hi ⟨x,hx⟩).elim⟩
  choose b hb using choose_label
  refine ⟨b,?_⟩
  rintro i j x ⟨hi,hj⟩
  obtain ⟨c,hc⟩ := meets Z conn cl.compl neg hj
  have eq : sheet Z j (Z.coordChange i j x (b i)) x = sheet Z i (b i) x :=
    Bundle.TotalSpace.mk_inj.mpr (Z.coordChange_comp _ _ _ x
      ⟨⟨hi,hj⟩,Z.mem_baseSet_at x⟩ (b i))
  have unique : ∀ a b c : Bit, a ≠ c → b ≠ c → a = b := by decide
  refine unique _ _ c ?_ ?_
  · intro e
    rw [e] at eq
    exact hc (eq.symm ▸ hb i x hi)
  · intro e
    exact hc (e ▸ hb j x hj)

end BitCover

open BitCover in
/-- Bit-valued cocycles on an open cover by preconnected sets are
coboundaries whenever the base admits no connected double cover. -/
theorem exact_of_no_two [T2Space X] [ConnectedSpace X]
    (U : ι → Set X) (op : ∀ i, IsOpen (U i)) (conn : ∀ i, IsPreconnected (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (k : ι → ι → ZMod 2) (diag : ∀ i, k i i = 0)
    (cocycle : ∀ i j l, (U i ∩ U j ∩ U l).Nonempty → k i j + k j l = k i l)
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ b : ι → ZMod 2, ∀ i j, (U i ∩ U j).Nonempty → b i + b j = k i j := by
  letI : TopologicalSpace Bit := ⊥
  letI : DiscreteTopology Bit := ⟨rfl⟩
  choose idx mem using cov
  let Z : FiberBundleCore ι X Bit :=
    { baseSet := U
      isOpen_baseSet := op
      indexAt := idx
      mem_baseSet_at := mem
      coordChange := fun i j _ v => v + k i j
      coordChange_self := fun i _ _ v => by rw [diag i,add_zero]
      continuousOn_coordChange := fun i j =>
        ((continuous_of_discreteTopology (f := fun v : Bit => v + k i j)).comp
          continuous_snd).continuousOn
      coordChange_comp := fun i j l x hx v => by rw [add_assoc,cocycle i j l ⟨x,hx⟩] }
  obtain ⟨b,hb⟩ := labels Z conn stop
  refine ⟨b,?_⟩
  rintro i j ⟨x,hx⟩
  have e : b i + k i j = b j := hb i j x hx
  rw [← e,← add_assoc,ZModModule.add_self,zero_add]

end
end WeakSakuma

end

section
/-! ## Nerve -/

/-!
# From transition bits on vertex stars to exact edge cochains

The nerve conditions concern the geometry of the vertex stars alone.
A pair of distinct stars meets exactly when there is an edge. Every
triple intersection on distinct vertices is witnessed by a triangle
with the three specified edges in some order.
-/

namespace WeakSakuma.Terminal
noncomputable section

variable {X : Type} {I : Type}

/-- This is the conclusion supplied by the absence of a connected
double cover, applied to one transition function at a time. -/
def CoversExact (U : I → Set X) : Prop :=
  ∀ k : I → I → Bit, (∀ i, k i i = 0) →
    (∀ i j l, (U i ∩ U j ∩ U l).Nonempty → k i j + k j l = k i l) →
    ∃ b : I → Bit, ∀ i j, (U i ∩ U j).Nonempty → b i + b j = k i j

namespace Skeleton
variable (S : Skeleton) (U : Fin S.v → Set X)

structure Nerve : Prop where
  distinct : ∀ e, S.left e ≠ S.right e
  unique : ∀ {a b u v}, S.Ends a u v → S.Ends b u v → a = b
  pairs : ∀ u v, (U u ∩ U v).Nonempty ↔ u = v ∨ ∃ a, S.Ends a u v
  triples : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → (U u ∩ U v ∩ U w).Nonempty →
    ∃ a b c t, S.Ends a u v ∧ S.Ends b v w ∧ S.Ends c u w ∧
      [a,b,c].Perm [S.i t,S.j t,S.k t]

/-- Nonedges receive the value zero. Their values never enter an
equation on a nonempty overlap. -/
def transition (x : Vec S.e) (u v : Fin S.v) : Bit := by
  classical
  exact if h : ∃ e, S.Ends e u v then x h.choose else 0

theorem transition_edge (h : S.Nerve U) (x : Vec S.e) {e u v} (he : S.Ends e u v) :
    S.transition x u v = x e := by
  have yes : ∃ a, S.Ends a u v := ⟨e, he⟩
  rw [transition,dif_pos yes,h.unique yes.choose_spec he]

theorem transition_diag (h : S.Nerve U) (x : Vec S.e) (u) :
    S.transition x u u = 0 := by
  have no : ¬ ∃ a, S.Ends a u u := by
    rintro ⟨a, ⟨l,r⟩ | ⟨l,r⟩⟩ <;> exact h.distinct a (l.trans r.symm)
  rw [transition,dif_neg no]

theorem transition_symm (h : S.Nerve U) (x : Vec S.e) (u v)
    (meet : (U u ∩ U v).Nonempty) :
    S.transition x u v = S.transition x v u := by
  rcases (h.pairs u v).mp meet with rfl|⟨e,ends⟩
  · rfl
  have rev : S.Ends e v u := ends.symm
  rw [S.transition_edge U h x ends,S.transition_edge U h x rev]

theorem transition_triangle (h : S.Nerve U) {x : Vec S.e}
    (cocycle : ∀ t, x (S.i t) + x (S.j t) + x (S.k t) = 0)
    (u v w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    S.transition x u v + S.transition x v w = S.transition x u w := by
  by_cases uv : u = v
  · subst v
    rw [S.transition_diag U h, zero_add]
  by_cases vw : v = w
  · subst w
    rw [S.transition_diag U h, add_zero]
  by_cases uw : u = w
  · subst w
    obtain ⟨p,hp,_⟩ := meet
    rw [S.transition_symm U h x u v ⟨p,hp⟩, ZModModule.add_self, S.transition_diag U h]
  obtain ⟨a,b,c,t,ab,bc,ac,perm⟩ := h.triples u v w uv vw uw meet
  rw [S.transition_edge U h x ab, S.transition_edge U h x bc, S.transition_edge U h x ac]
  have eq : x a + x b + x c = x (S.i t) + x (S.j t) + x (S.k t) := by
    simpa [add_assoc] using (perm.map x).sum_eq
  exact (eq_neg_of_add_eq_zero_left (eq.trans (cocycle t))).trans (ZMod.neg_eq_self_mod_two _)

/-- No linear-algebraic exactness of the triangulation is assumed. -/
theorem nerve_exact (h : S.Nerve U) (exactness : CoversExact U) : S.AllExact := by
  intro x cocycle
  obtain ⟨b,labels⟩ := exactness (S.transition x) (S.transition_diag U h x)
    (S.transition_triangle U h cocycle)
  refine ⟨b,?_⟩
  intro e
  have ends : S.Ends e (S.left e) (S.right e) := Or.inl ⟨rfl,rfl⟩
  have overlap := (h.pairs _ _).mpr (Or.inr ⟨e,ends⟩)
  exact (labels _ _ overlap).trans (S.transition_edge U h x ends)

end Skeleton

/-- Arithmetic conclusion for the cut at the last neighborhood,
starting from a star cover with exact transition data. -/
theorem nerve_cut (N : Level) (h : N.Geometry) (U : Fin N.sk.v → Set X)
    (nerve : N.sk.Nerve U) (exactness : CoversExact U)
    (b : Fin N.c) (C : (N.surface b).Cut) :
    C.n = 2 ∧ ∀ i, (C.pieces i).chi = 1 :=
  terminal_cut N h (N.sk.nerve_exact U nerve exactness) b C

end
end WeakSakuma.Terminal

end

section
/-! ## Circle -/

/-!
# Winding of circle-valued loops

We use the quotient by the period one. A lift may start over any representative
of the basepoint. Its displacement is independent of this choice.
-/

namespace WeakSakuma
open unitInterval

/-- The endpoint displacement of a lifted circle loop is an integer. -/
theorem circle_lift_integer {a : I → ℝ}
    (e : (a 1 : AddCircle (1 : ℝ)) = (a 0 : AddCircle (1 : ℝ))) :
    ∃ n : ℤ, a 1 = a 0 + n := by
  have hz : ((a 1 - a 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, e, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, sub_eq_iff_eq_add'.mp hn.symm⟩

/-- The difference between two lifts of the same path is constant. -/
theorem circle_lift_delta {a b : I → ℝ} (ca : Continuous a) (cb : Continuous b)
    (e : ∀ t, (a t : AddCircle (1 : ℝ)) = (b t : AddCircle (1 : ℝ))) :
    a 1 - a 0 = b 1 - b 0 := by
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  refine (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
    (g := fun t => a t - b t) (ca.sub cb) ?_ 1 0
  intro s t
  rw [AddCircle.coe_sub, AddCircle.coe_sub, e s, e t, sub_self, sub_self]

theorem circle_lift_unique {u : I → AddCircle (1 : ℝ)} {a b : I → ℝ} {n m : ℤ}
    (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = u t)
    (hb : ∀ t, (b t : AddCircle (1 : ℝ)) = u t)
    (ea : a 1 = a 0 + n) (eb : b 1 = b 0 + m) : n = m := by
  have d := circle_lift_delta ca cb (fun t => (ha t).trans (hb t).symm)
  rw [ea, eb, add_sub_cancel_left, add_sub_cancel_left] at d
  exact Int.cast_injective d

/-- A closed real lift contracts by linear interpolation. -/
theorem circle_fills_of_zero {u : I → AddCircle (1 : ℝ)} {a : I → ℝ}
    (ca : Continuous a) (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = u t)
    (ea : a 1 = a 0) : Fills u := by
  let H : I × I → ℝ := fun z => (1 - z.1.val) * a z.2
  have c : Continuous H := (continuous_const.sub continuous_fst.subtype_val).mul
    (ca.comp continuous_snd)
  refine ⟨fun z => (H z : AddCircle (1 : ℝ)), (AddCircle.continuous_mk' _).comp c,
    fun t => ?_, fun t => ?_, fun s => ?_⟩
  · simpa [H] using ha t
  · simp [H]
  · simp [H, ea]

/-- Every continuous path in the circle has a continuous real lift. -/
theorem circle_path_lift (u : I → AddCircle (1 : ℝ)) (c : Continuous u) :
    ∃ a : I → ℝ, Continuous a ∧ ∀ t, (a t : AddCircle (1 : ℝ)) = u t := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u 0)
  obtain ⟨a, ha, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts
    ⟨u, c⟩ x hx.symm
  exact ⟨a, a.continuous, fun t => congrFun ha t⟩

/-- The winding number of a loop is the integral displacement of any lift. -/
theorem circle_lift (u : I → AddCircle (1 : ℝ)) (c : Continuous u) (e : u 1 = u 0) :
    ∃ (a : I → ℝ) (n : ℤ), Continuous a ∧
      (∀ t, (a t : AddCircle (1 : ℝ)) = u t) ∧ a 1 = a 0 + n := by
  obtain ⟨a, ca, ha⟩ := circle_path_lift u c
  obtain ⟨n, hn⟩ := circle_lift_integer (a := a) ((ha 1).trans (e.trans (ha 0).symm))
  exact ⟨a, n, ca, ha, hn⟩

/-- Transport a real lift across a free homotopy of loops.
The two ends of the lifted paths trace lifts of the same moving basepoint,
so their difference stays constant. -/
theorem circle_lift_transport (H : I × I → AddCircle (1 : ℝ)) (c : Continuous H)
    (e : ∀ s, H (s,1) = H (s,0)) {a : I → ℝ} {n : ℤ} (ca : Continuous a)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = H (0,t)) (ea : a 1 = a 0 + n) :
    ∃ b : I → ℝ, Continuous b ∧ (∀ t, (b t : AddCircle (1 : ℝ)) = H (1,t)) ∧
      b 1 = b 0 + n := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let G : C(I × I, AddCircle (1 : ℝ)) := ⟨H, c⟩
  let A : C(I, ℝ) := ⟨a, ca⟩
  have z : ∀ t, G (0,t) = (A t : AddCircle (1 : ℝ)) := fun t => (ha t).symm
  let F := cov.liftHomotopy G A z
  have hF (s t : I) : (F (s,t) : AddCircle (1 : ℝ)) = H (s,t) :=
    congrFun (cov.liftHomotopy_lifts G A z) (s,t)
  have h0 (t : I) : F (0,t) = a t := cov.liftHomotopy_zero G A z t
  have d := circle_lift_delta (a := fun s => F (s,1)) (b := fun s => F (s,0))
    (F.continuous.comp (continuous_id.prodMk continuous_const))
    (F.continuous.comp (continuous_id.prodMk continuous_const))
    (fun s => (hF s 1).trans ((e s).trans (hF s 0).symm))
  refine ⟨fun t => F (1,t), F.continuous.comp (continuous_const.prodMk continuous_id),
    hF 1, ?_⟩
  have h : F (1,1) - F (1,0) = F (0,1) - F (0,0) := sub_eq_sub_iff_sub_eq_sub.mp d
  rw [h0, h0, ea, add_sub_cancel_left] at h
  exact sub_eq_iff_eq_add'.mp h

/-- Winding is invariant under free homotopy of loops. -/
theorem circle_lift_homotopy (H : I × I → AddCircle (1 : ℝ)) (c : Continuous H)
    (e : ∀ s, H (s,1) = H (s,0)) {a b : I → ℝ} {n m : ℤ}
    (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = H (0,t))
    (hb : ∀ t, (b t : AddCircle (1 : ℝ)) = H (1,t))
    (ea : a 1 = a 0 + n) (eb : b 1 = b 0 + m) : n = m := by
  obtain ⟨d, cd, hd, ed⟩ := circle_lift_transport H c e ca ha ea
  exact circle_lift_unique (u := fun t => H (1,t)) cd cb hd hb ed eb

/-- Any loop freely homotopic to the positive longitude admits a lift of displacement one. -/
theorem circle_lift_one_of_homotopy (u : I → AddCircle (1 : ℝ))
    (H : I × I → AddCircle (1 : ℝ)) (c : Continuous H)
    (e : ∀ s, H (s,1) = H (s,0))
    (z : ∀ t, H (0,t) = (t.val : AddCircle (1 : ℝ))) (o : ∀ t, H (1,t) = u t) :
    ∃ a : I → ℝ, Continuous a ∧ (∀ t, (a t : AddCircle (1 : ℝ)) = u t) ∧
      a 1 = a 0 + 1 := by
  obtain ⟨a, ca, ha, ea⟩ := circle_lift_transport H c e (a := fun t => t.val) (n := 1)
    continuous_subtype_val (fun t => (z t).symm) (by simp)
  exact ⟨a, ca, fun t => (ha t).trans (o t), by simpa using ea⟩

/-- A circle loop that fills has vanishing winding. -/
theorem Fills.circle_lift_zero {u : I → AddCircle (1 : ℝ)} (h : Fills u)
    {a : I → ℝ} {n : ℤ} (ca : Continuous a)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = u t) (ea : a 1 = a 0 + n) : n = 0 := by
  obtain ⟨H, c, z, o, e⟩ := h
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (H (1,0))
  exact circle_lift_homotopy H c (fun s => (e s).symm) (b := fun _ => x)
    ca continuous_const (fun t => (ha t).trans (z t).symm)
    (fun t => hx.trans (o t).symm) ea (by simp)

theorem circle_fills_iff {u : I → AddCircle (1 : ℝ)} {a : I → ℝ} {n : ℤ}
    (ca : Continuous a) (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = u t)
    (ea : a 1 = a 0 + n) : Fills u ↔ n = 0 := by
  refine ⟨fun h => h.circle_lift_zero ca ha ea, fun hn => ?_⟩
  exact circle_fills_of_zero ca ha (by simpa [hn] using ea)

end WeakSakuma

end

section
/-! ## FiniteDisk -/

/-!
# Removing a point from a filling relative to its boundary

The finite triangular approximation can move a little in a single
common direction and miss a given point. Only the new boundary loop
needs to be connected back to the original one.
-/

namespace WeakSakuma
open Set
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each triangle lies in the translate of the span of two vectors,
including when its vertices are collinear or equal. -/
theorem triangle_translate (dim : 3 ≤ Module.finrank ℝ E)
    {D : Type*} (G : D → E) {S : Set E} (hs : S.Finite)
    (cover : ∀ x, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ u v w : ℝ,
      0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ G x = u • a + v • b + w • c)
    (p : E) {ε : ℝ} (he : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ x, G x + v ≠ p := by
  letI := hs.fintype
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let a (i : S × S × S) := i.1.val
  let d (i : S × S × S) (j : Bool) := (if j then i.2.1.val else i.2.2.val) - a i
  let V (i : S × S × S) := Submodule.span ℝ (range (d i))
  apply affine_translate G a V _ _ p he
  · intro i hi
    have h := finrank_le_of_span_eq_top (R := ℝ) (v := d i) hi
    simp only [Fintype.card_bool] at h
    omega
  · intro x
    obtain ⟨b, hb, c, hc, e, he', u, v, w, _, _, _, sum, hg⟩ := cover x
    let i : S × S × S := (⟨b,hb⟩,⟨c,hc⟩,⟨e,he'⟩)
    have dc : c - b ∈ V i := Submodule.subset_span (show c - b ∈ range (d i) from ⟨true,rfl⟩)
    have de : e - b ∈ V i := Submodule.subset_span (show e - b ∈ range (d i) from ⟨false,rfl⟩)
    refine ⟨i, ?_⟩
    change G x - b ∈ V i
    have eq : G x - b = v • (c - b) + w • (e - b) := by
      rw [hg, show u = 1 - v - w by linarith]
      module
    rw [eq]
    exact (V i).add_mem ((V i).smul_mem v dc) ((V i).smul_mem w de)

/-- A nearby filling can be joined to the exact boundary by straight
segments lying in the specified neighborhood. -/
theorem Fills.of_nearby {U : Set E} {f g : I → U}
    (h : Fills g) (cf : Continuous f) (e : f 0 = f 1)
    {ε : ℝ} (safe : Metric.thickening ε (range (fun t => (f t).val)) ⊆ U)
    (close : ∀ t, dist (g t).val (f t).val < ε) : Fills f := by
  have cg : Continuous g := by
    obtain ⟨H, c, z, _, _⟩ := h
    rw [← funext z]
    exact c.comp (continuous_const.prodMk continuous_id)
  have eg : g 0 = g 1 := by
    obtain ⟨H, _, z, _, seam⟩ := h
    rw [← z, ← z 1, seam]
  let F (z : I × I) := (f z.2).val + (1 - z.1.val) • ((g z.2).val - (f z.2).val)
  have cF : Continuous F := by
    have c := (cf.comp (continuous_snd (X := I))).subtype_val
    exact c.add ((continuous_const.sub continuous_fst.subtype_val).smul
      ((cg.comp continuous_snd).subtype_val.sub c))
  have mem (z : I × I) : F z ∈ U := by
    refine safe (Metric.mem_thickening_iff.mpr ⟨(f z.2).val, mem_range_self z.2, ?_⟩)
    have hdist := dist_translate_segment (f z.2).val ((g z.2).val - (f z.2).val)
      (unitInterval.symm z.1)
    rw [← dist_eq_norm] at hdist
    exact hdist.trans_lt (close z.2)
  refine h.of_homotopy (fun z => ⟨F z, mem z⟩) (cF.subtype_mk _) ?_ ?_ ?_
  · intro t
    apply Subtype.ext
    simp [F]
  · intro t
    apply Subtype.ext
    simp [F]
  · intro s
    apply Subtype.ext
    simp [F,e,eg]

/-- An exact boundary loop that avoids the point still fills after
puncturing its open ambient set. -/
theorem Fills.avoid_point (dim : 3 ≤ Module.finrank ℝ E)
    {U : Set E} (openU : IsOpen U) {f : I → U} (h : Fills f)
    (p : E) (miss : ∀ t, (f t).val ≠ p) :
    Fills (fun t => (⟨(f t).val, (f t).property, miss t⟩ : ↥(U \ {p}))) := by
  obtain ⟨A, cA, zA, oA, eA⟩ := h
  let H (z : I × I) := (A (z.2,z.1)).val
  have cH : Continuous H := (cA.comp (continuous_snd.prodMk continuous_fst)).subtype_val
  have eH (t : I) : H (0,t) = H (1,t) := congrArg Subtype.val (eA t)
  have oH (s : I) : H (s,1) = H (0,1) := congrArg Subtype.val (oA s)
  have zH (t : I) : H (t,0) = (f t).val := congrArg Subtype.val (zA t)
  let u (t : I) := (⟨(f t).val, (f t).property, miss t⟩ : ↥(U \ {p}))
  have cf : Continuous f := by
    rw [← funext zA]
    exact cA.comp (continuous_const.prodMk continuous_id)
  have cu : Continuous u := cf.subtype_val.subtype_mk _
  have eu : u 0 = u 1 := Subtype.ext ((zH 0).symm.trans ((eH 0).trans (zH 1)))
  have inside : range H ⊆ U := by rintro _ ⟨z,rfl⟩; exact (A _).property
  have bd : range (fun t => (u t).val) ⊆ U \ {p} := by
    rintro _ ⟨t,rfl⟩
    exact (u t).property
  obtain ⟨r, hr, safe⟩ := (isCompact_range cH).exists_thickening_subset_open openU inside
  obtain ⟨s, hs, edge⟩ := (isCompact_range cu.subtype_val).exists_thickening_subset_open
    (openU.sdiff isClosed_singleton) bd
  have pos := half_pos (lt_min hr hs)
  obtain ⟨G, cG, eG, oG, near, S, finite, _, cover⟩ := Approx.triangles H cH eH oH pos
  obtain ⟨v, small, avoids⟩ := triangle_translate dim G finite cover p pos
  have close (z) : dist (G z + v) (H z) < min r s := by
    apply lt_of_le_of_lt (dist_triangle (G z + v) (G z) (H z))
    rw [add_comm (G z), dist_add_self_left]
    exact (add_lt_add small (near z)).trans_eq (add_halves _)
  have mem (z) : G z + v ∈ U \ {p} :=
    ⟨safe (Metric.mem_thickening_iff.mpr ⟨H z, mem_range_self z,
      (lt_min_iff.mp (close z)).1⟩), avoids z⟩
  let g (t : I) := (⟨G (t,0) + v, mem (t,0)⟩ : ↥(U \ {p}))
  have fill : Fills g := by
    refine ⟨fun z => ⟨G (z.2,z.1) + v, mem (z.2,z.1)⟩,
      ((cG.comp (continuous_snd.prodMk continuous_fst)).add continuous_const).subtype_mk _,
      fun t => rfl, fun t => ?_, fun t => ?_⟩
    · exact Subtype.ext (congrArg (· + v) ((oG t).trans (oG 0).symm))
    · exact Subtype.ext (congrArg (· + v) (eG t))
  refine fill.of_nearby cu eu edge (fun t => ?_)
  change dist (G (t,0) + v) (f t).val < s
  rw [← zH]
  exact (lt_min_iff.mp (close (t,0))).2

/-- The statement in ambient coordinates. The new contraction starts
at the original parametrized loop, including its basepoint. -/
theorem remove_point_from_filling (dim : 3 ≤ Module.finrank ℝ E)
    {U : Set E} (openU : IsOpen U) {f : I → E}
    (H : I × I → E) (c : Continuous H) (inside : ∀ z, H z ∈ U)
    (z : ∀ t, H (0,t) = f t) (o : ∀ t, H (1,t) = H (1,0))
    (e : ∀ s, H (s,0) = H (s,1)) (p : E) (miss : ∀ t, f t ≠ p) :
    ∃ G : I × I → E, Continuous G ∧ (∀ z, G z ∈ U \ {p}) ∧
      (∀ t, G (0,t) = f t) ∧ (∀ t, G (1,t) = G (1,0)) ∧
      (∀ s, G (s,0) = G (s,1)) := by
  let u (t : I) := (⟨f t, (z t) ▸ inside (0,t)⟩ : U)
  have h : Fills u := ⟨fun w => ⟨H w, inside w⟩, c.subtype_mk _,
    fun t => Subtype.ext (z t), fun t => Subtype.ext (o t), fun s => Subtype.ext (e s)⟩
  obtain ⟨G, cG, zG, oG, eG⟩ := h.avoid_point dim openU p miss
  exact ⟨fun w => (G w).val, cG.subtype_val, fun w => (G w).property,
    fun t => congrArg Subtype.val (zG t), fun t => congrArg Subtype.val (oG t),
    fun s => congrArg Subtype.val (eG s)⟩

end WeakSakuma

end

section
/-! ## Combine -/

/-!
# Turning any finite signed family into one slope

First move each loop to its linear representative by a free homotopy.
This puts all loops at a common base point. Concatenation then adds the
two integer coordinates, even for loops with opposite orientations.
-/
namespace WeakSakuma
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f : Tor → X}

theorem fill_standard (cf : Continuous f) {a b : I → ℝ} {n m : ℤ}
    (ca : Continuous a) (cb : Continuous b)
    (na : a 1 = a 0 + n) (mb : b 1 = b 0 + m) (h : Fills (f ∘ liftPair a b)) :
    Fills (f ∘ torusLoop n m) := by
  apply h.of_homotopy (fun z => f (modOne (interp a n z),modOne (interp b m z)))
  · exact cf.comp ((modOne_cont.comp (interp_cont ca n)).prodMk
      (modOne_cont.comp (interp_cont cb m)))
  · intro t
    simp [interp,liftPair]
  · intro t
    simp [interp,torusLoop]
  · intro s
    rw [interp_closed na s,interp_closed mb s]

theorem fill_constant (x : X) : Fills (fun _ : I => x) :=
  ⟨fun _ => x,continuous_const,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem fill_concat {x : X} {p q : Path x x} (hp : Fills p) (hq : Fills q) :
    Fills (p.trans q) := by
  have both := ((fills_iff p).mp hp).hcomp ((fills_iff q).mp hq)
  have eq : (Path.refl x).trans (Path.refl x) = Path.refl x := by
    apply Path.ext
    funext t
    rw [Path.trans_apply]
    split <;> rfl
  rw [eq] at both
  exact (fills_iff _).mpr both

theorem fill_sum (cf : Continuous f) {n m k l : ℤ}
    (h : Fills (f ∘ torusLoop n m)) (g : Fills (f ∘ torusLoop k l)) :
    Fills (f ∘ torusLoop (n+k) (m+l)) := by
  have both := fill_concat (p := canonical cf n m) (q := canonical cf k l) h g
  rw [canonical_concat] at both
  exact fill_standard cf (brokenSeg_cont n k) (brokenSeg_cont m l)
    (brokenSeg_diff n k) (brokenSeg_diff m l) both

theorem fill_list (cf : Continuous f) (ns : List ℤ)
    (h : ∀ n ∈ ns, ∃ m, Fills (f ∘ torusLoop n m)) :
    ∃ m, Fills (f ∘ torusLoop ns.sum m) := by
  induction ns with
  | nil =>
    refine ⟨0,?_⟩
    have eq : (f ∘ torusLoop ([] : List ℤ).sum 0) = fun _ => f (0,0) := by
      funext t
      simp [torusLoop]
    rw [eq]
    exact fill_constant _
  | cons a ns ih =>
    obtain ⟨m,hm⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l,hl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    exact ⟨m+l, by rw [List.sum_cons]; exact fill_sum cf hm hl⟩

theorem simple_slope (cf : Continuous f) (inj : Function.Injective f)
    (ns : List ℤ) (one : ns.sum = 1)
    (h : ∀ n ∈ ns, ∃ m, Fills (f ∘ torusLoop n m)) :
    ∃ m : ℤ, Function.Injective (f ∘ twist m) ∧
      Fills (fun t : I => f (twist m (modOne t.val))) := by
  obtain ⟨m,hm⟩ := fill_list cf ns h
  rw [one] at hm
  refine ⟨m,inj.comp (fun _ _ e => congrArg Prod.fst e),?_⟩
  simpa only [Function.comp_def,torusLoop_unit] using hm

end
end WeakSakuma

end

section
/-! ## Push -/

/-!
# Pushing the exterior away from the closed tube

The radial coordinate r in [1,2] is replaced by r + (2-r)t/2.
At t=0 every point stays fixed. At positive times the entire exterior,
including its original boundary, misses the closed unit tube.
-/
namespace WeakSakuma.Radial
open Set Function Topology
open scoped unitInterval
noncomputable section

def DoubleTube : Set Domain := {p | ‖p.2‖ ≤ 2}
def OpenDouble : Set Domain := {p | ‖p.2‖ < 2}

variable {X : Type*}

theorem compact_double : IsCompact DoubleTube := by
  have eq : DoubleTube = (univ : Set (AddCircle (1 : ℝ))) ×ˢ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    ext p
    simp [DoubleTube, Metric.mem_closedBall]
  rw [eq]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem unit_inj (F : Domain → X) (hi : Set.InjOn F DoubleTube) : Set.InjOn F Tube :=
  hi.mono (fun _ h => (show ‖_‖ ≤ (1 : ℝ) from h).trans one_lt_two.le)

theorem unit_open [TopologicalSpace X] [T2Space X] (F : Domain → X)
    (hc : Continuous F) (hi : Set.InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    IsOpen (F '' OpenTube) := by
  let S := DoubleTube ∩ {p : Domain | 1 ≤ ‖p.2‖}
  have cs : IsCompact S :=
    compact_double.inter_right (isClosed_le continuous_const continuous_snd.norm)
  have eq : F '' OpenTube = (F '' OpenDouble) ∩ (F '' S)ᶜ := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hp2 := (show ‖p.2‖ < 1 from hp).trans one_lt_two
      refine ⟨⟨p,hp2,rfl⟩,?_⟩
      rintro ⟨q,⟨hq,hq1⟩,e⟩
      exact (not_le.mpr (show ‖p.2‖ < 1 from hp))
        (by rw [← hi hq hp2.le e]; exact hq1)
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,show ‖p.2‖ < 1 from lt_of_not_ge fun le => h ⟨p,⟨(show ‖p.2‖ < 2 from hp).le,le⟩,rfl⟩,rfl⟩
  rw [eq]
  exact ho.inter (cs.image hc).isClosed.isOpen_compl

def inflate (t : I) (p : Domain) : Domain :=
  (p.1,(1 + ((2 - ‖p.2‖) * t.val / 2) / ‖p.2‖) • p.2)

theorem inflate_start (p : Domain) : inflate 0 p = p := by
  simp [inflate]

theorem inflate_outer (t : I) {p : Domain} (h : ‖p.2‖ = 2) : inflate t p = p := by
  simp [inflate,h]

theorem inflate_unit (t : I) {p : Domain} (h : ‖p.2‖ = 1) :
    inflate t p = (p.1,(1+t.val/2) • p.2) := by
  simp [inflate,h,show (2:ℝ) - 1 = 1 by norm_num]

theorem inflate_radius (t : I) {p : Domain} (lo : 1 ≤ ‖p.2‖) (hi : ‖p.2‖ ≤ 2) :
    ‖(inflate t p).2‖ = ‖p.2‖ + (2 - ‖p.2‖) * t.val / 2 := by
  have pos : 0 < ‖p.2‖ := zero_lt_one.trans_le lo
  have nn : 0 ≤ 1 + ((2 - ‖p.2‖) * t.val / 2) / ‖p.2‖ :=
    add_nonneg zero_le_one (div_nonneg
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hi) t.property.1) (by norm_num)) pos.le)
  simp only [inflate,norm_smul_of_nonneg nn,add_mul,one_mul,div_mul_cancel₀ _ pos.ne']

/-- Every time slice leaves the preceding open collar empty. -/
theorem inflate_bounds (t : I) {p : Domain}
    (lo : 1 ≤ ‖p.2‖) (hi : ‖p.2‖ ≤ 2) :
    1 + t.val/2 ≤ ‖(inflate t p).2‖ ∧ ‖(inflate t p).2‖ ≤ 2 := by
  rw [inflate_radius t lo hi]
  constructor
  · have le := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr lo)
    linarith
  · have le := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hi)
    linarith

theorem inflate_range {t : I} (ht : 0 < t.val) {p : Domain}
    (lo : 1 ≤ ‖p.2‖) (hi : ‖p.2‖ ≤ 2) :
    1 < ‖(inflate t p).2‖ ∧ ‖(inflate t p).2‖ ≤ 2 := by
  obtain ⟨a,b⟩ := inflate_bounds t lo hi
  exact ⟨by linarith,b⟩

variable [TopologicalSpace X] [T2Space X]

theorem exists_push_clear (F : Domain → X) (hc : Continuous F) (hi : Set.InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ H : I × exterior F → X, Continuous H ∧
      (∀ x, H (0,x) = x.val) ∧
      (∀ t : I, 0 < t.val → ∀ x, H (t,x) ∉ F '' Tube) ∧
      (∀ (t : I) (p : Domain), ‖p.2‖ = 1 → ∀ h : F p ∈ exterior F,
        H (t,⟨F p,h⟩) = F (p.1,(1+t.val/2) • p.2)) ∧
      ∀ (t : I) x, H (t,x) ∉ F '' {p | ‖p.2‖ < 1 + t.val/2} := by
  classical
  letI : CompactSpace DoubleTube := isCompact_iff_compactSpace.mp compact_double
  letI : Nonempty DoubleTube := ⟨⟨(0,0), by simp [DoubleTube]⟩⟩
  let G : DoubleTube → X := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := hc.comp continuous_subtype_val
  have emb := cg.isClosedEmbedding inj
  let j : I × exterior F → X := fun x => x.2.val
  have cj : Continuous j := continuous_snd.subtype_val
  let U := j ⁻¹' (F '' DoubleTube)
  let E := j ⁻¹' (F '' OpenDouble)ᶜ
  have cu : IsClosed U := (compact_double.image hc).isClosed.preimage cj
  have ce : IsClosed E := ho.isClosed_compl.preimage cj
  have cover : U ∪ E = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : j x ∈ F '' OpenDouble
    · obtain ⟨p,hp,eq⟩ := hx
      exact Or.inl ⟨p,(show ‖p.2‖ < 2 from hp).le,eq⟩
    exact Or.inr hx
  let g : I × exterior F → DoubleTube := fun x => invFun G (j x)
  have back (x : I × exterior F) (hx : x ∈ U) : G (g x) = j x := by
    obtain ⟨p,hp,eq⟩ := hx
    have ep : G ⟨p,hp⟩ = j x := eq
    change G (invFun G (j x)) = j x
    rw [← ep, leftInverse_invFun inj _]
  have cginv : ContinuousOn g U := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact cj.continuousOn.congr (fun x hx => back x hx)
  let f : I × exterior F → Domain := fun x => (g x).val
  have cf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn cginv
  have lo (x : I × exterior F) (hx : x ∈ U) : 1 ≤ ‖(f x).2‖ :=
    le_of_not_gt (fun lt => x.2.property ⟨f x,lt,back x hx⟩)
  have high (x) : ‖(f x).2‖ ≤ 2 := (g x).property
  have cp : ContinuousOn (fun x => F (inflate x.1 (f x))) U := by
    apply hc.comp_continuousOn
    have ct : ContinuousOn (fun x : I × exterior F => x.1.val) U :=
      continuous_fst.subtype_val.continuousOn
    have ca : ContinuousOn (fun x => (2 - ‖(f x).2‖) * x.1.val / 2) U :=
      ((continuousOn_const.sub cf.snd.norm).mul ct).div_const _
    have cb : ContinuousOn (fun x => 1 + ((2 - ‖(f x).2‖) * x.1.val / 2) / ‖(f x).2‖) U :=
      continuousOn_const.add (ca.div cf.snd.norm (fun x hx => (zero_lt_one.trans_le (lo x hx)).ne'))
    exact cf.fst.prodMk (cb.smul cf.snd)
  let H : I × exterior F → X := fun x => if x ∈ U then F (inflate x.1 (f x)) else j x
  have outside (x) (hx : x ∈ E) : H x = j x := by
    by_cases mem : x ∈ U
    · have bound : ‖(f x).2‖ = 2 :=
        le_antisymm (high x) (le_of_not_gt fun lt => hx ⟨f x,lt,back x mem⟩)
      simp only [H, if_pos mem, inflate_outer _ bound]
      exact back x mem
    exact if_neg mem
  have ch : Continuous H := by
    apply continuousOn_univ.mp
    rw [← cover]
    exact (cp.congr (g := H) (fun _ hx => if_pos hx)).union_of_isClosed
      (cj.continuousOn.congr outside) cu ce
  have clear (t : I) (x : exterior F) : H (t,x) ∉ F '' {p | ‖p.2‖ < 1 + t.val/2} := by
    rintro ⟨p,hp,eq⟩
    change ‖p.2‖ < 1 + t.val/2 at hp
    have hp2 : p ∈ DoubleTube := by
      change ‖p.2‖ ≤ 2
      linarith [t.property.2]
    by_cases mem : (t,x) ∈ U
    · obtain ⟨bound,le⟩ := inflate_bounds t (lo _ mem) (high _)
      simp only [H, if_pos mem] at eq
      exact (not_lt.mpr bound) (by rw [← hi hp2 le eq]; exact hp)
    exact mem ⟨p,hp2,eq.trans (if_neg mem)⟩
  refine ⟨H,ch,?_,?_,?_,clear⟩
  · intro x
    by_cases mem : (0,x) ∈ U
    · simp only [H,if_pos mem,inflate_start]
      exact back (0,x) mem
    exact if_neg mem
  · intro t ht x
    rintro ⟨p,hp,eq⟩
    have h : ‖p.2‖ ≤ 1 := hp
    exact clear t x ⟨p,show ‖p.2‖ < 1 + t.val/2 by linarith,eq⟩
  · intro t p unit h
    let x : I × exterior F := (t,⟨F p,h⟩)
    have hp2 : p ∈ DoubleTube := unit.le.trans one_lt_two.le
    have mem : x ∈ U := ⟨p,hp2,rfl⟩
    have e : f x = p := congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp2⟩ : DoubleTube))
    change H x = _
    rw [show H x = F (inflate t (f x)) from if_pos mem,e,inflate_unit t unit]

theorem exists_push (F : Domain → X) (hc : Continuous F) (hi : Set.InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ H : I × exterior F → X, Continuous H ∧
      (∀ x, H (0,x) = x.val) ∧
      (∀ t : I, 0 < t.val → ∀ x, H (t,x) ∉ F '' Tube) ∧
      ∀ (t : I) (p : Domain), ‖p.2‖ = 1 → ∀ h : F p ∈ exterior F,
        H (t,⟨F p,h⟩) = F (p.1,(1+t.val/2) • p.2) := by
  obtain ⟨H,c,z,out,rim,_⟩ := exists_push_clear F hc hi ho
  exact ⟨H,c,z,out,rim⟩

end
end WeakSakuma.Radial

end

section
/-! ## Surgery -/

/-!
# Cutting out a nested pair of double circles

We keep the outer annulus of the source disk and the cap inside the
smaller circle. A homeomorphism of the two traces is recovered from
equality of their images and extended radially over the cap. For a
projected disk whose intersections with its deck translate consist of
the two circles, a single cross-pair suffices to prove that the deck
map exchanges them. This treats a clean nested pair topologically.
-/

namespace WeakSakuma
open Set Topology Function
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

/-- Extend a circle homeomorphism over the entire closed disk, including
the center. The order of the boundary parametrization is unrestricted. -/
theorem extend_by_coning (h : 𝕋₁ ≃ₜ 𝕋₁) :
    ∃ g : StandardDisk ≃ₜ StandardDisk,
      ∀ s r, g (diskPoint (s,r)) = diskPoint (h s,r) := by
  let R (p : 𝕋₁ × I) := (h p.1,p.2)
  have cr : Continuous R := (h.continuous.comp continuous_fst).prodMk continuous_snd
  have ir : Injective R := by
    rintro ⟨s,r⟩ ⟨t,u⟩ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact Prod.ext (h.injective a) b
  have hd : IsSpanningDisk (diskBoundary ∘ h) (diskPoint ∘ R) := by
    refine ⟨diskPoint_spans.1.comp cr,fun _ => rfl,?_⟩
    intro p q
    exact (diskPoint_spans.2.2 (R p) (R q)).trans (or_congr ir.eq_iff Iff.rfl)
  obtain ⟨g,eg,eq⟩ := hd.embedding
  obtain ⟨u,hu⟩ := coneDisk_homeomorph
  let f := g ∘ u.symm
  have ef : IsClosedEmbedding f := eg.comp u.symm.isClosedEmbedding
  have radial (s : 𝕋₁) (r : I) : f (diskPoint (s,r)) = diskPoint (h s,r) := by
    unfold f
    rw [comp_apply,← hu,u.symm_apply_apply,eq]
    rfl
  have surj : Surjective f := by
    intro z
    obtain ⟨⟨s,r⟩,rfl⟩ := diskPoint_surjective z
    exact ⟨diskPoint (h.symm s,r),by rw [radial,h.apply_symm_apply]⟩
  let e := Equiv.ofBijective f ⟨ef.injective,surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ef.continuous,radial⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- Two parametrizations of the same simple curve determine a
homeomorphism of their parameter circles. -/
theorem trace_matching {u v : 𝕋₁ → X} (hu : IsEmbedding u) (hv : IsEmbedding v)
    (same : range u = range v) : ∃ h : 𝕋₁ ≃ₜ 𝕋₁, ∀ s, v (h s) = u s := by
  let m := hu.toHomeomorph.trans (Homeomorph.setCongr same)
  refine ⟨m.trans hv.toHomeomorph.symm,fun s => ?_⟩
  exact congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply (m s))

theorem boundary_emb : IsEmbedding diskBoundary := by
  have c : Continuous diskBoundary := diskPoint_spans.1.comp
    (continuous_id.prodMk continuous_const)
  refine (c.isClosedEmbedding ?_).isEmbedding
  intro s t e
  rcases (diskPoint_spans.2.2 (s,0) (t,0)).mp e with h | ⟨h,_⟩
  · exact congrArg Prod.fst h
  exact (zero_ne_one (show (0 : I) = 1 from h)).elim

/-- Attach any embedded cap meeting the annulus exactly along the
common simple curve, with no advance choice of matching parameters. -/
theorem splice_cap {A : 𝕋₁ × I → X} {D : StandardDisk → X}
    (a : IsEmbedding A) (d : IsEmbedding D)
    (same : range (fun s => A (s,1)) = range (D ∘ diskBoundary))
    (out : ∀ z : StandardDisk, ‖z.val‖ < 1 → D z ∉ range A) :
    ∃ E : StandardDisk → X, IsClosedEmbedding E ∧
      (∀ s, E (diskBoundary s) = A (s,0)) ∧ range E = range A ∪ range D := by
  have rim : IsEmbedding (fun s => A (s,1)) := by
    have c : Continuous (fun s => A (s,1)) :=
      a.continuous.comp (continuous_id.prodMk continuous_const)
    refine (c.isClosedEmbedding ?_).isEmbedding
    intro s t e
    exact (Prod.mk.inj (a.injective e)).1
  obtain ⟨h,matchH⟩ := trace_matching rim (d.comp boundary_emb) same
  obtain ⟨g,hg⟩ := extend_by_coning h
  let G := (D ∘ g) ∘ diskPoint
  have emb : IsEmbedding (D ∘ g) := d.comp g.isEmbedding
  have cap : IsSpanningDisk (fun s => A (s,1)) G := by
    refine ⟨emb.continuous.comp diskPoint_spans.1,?_,?_⟩
    · intro s
      unfold G
      rw [comp_apply,comp_apply,hg]
      exact matchH s
    exact fun p q => emb.injective.eq_iff.trans (diskPoint_spans.2.2 p q)
  have clean (s : 𝕋₁) (r : I) (hr : r ≠ 0) : G (s,r) ∉ range A := by
    unfold G
    rw [comp_apply,comp_apply,hg]
    apply out
    rw [diskPoint_norm]
    exact sub_lt_self _ (r.property.1.lt_of_ne (fun e => hr (Subtype.ext e.symm)))
  obtain ⟨H,hH,im⟩ := glue_annulus a cap clean
  obtain ⟨E,he,bd,heq⟩ := hH.standard_disk
  refine ⟨E,he,bd,?_⟩
  rw [heq,im]
  unfold G
  rw [diskPoint_surjective.range_comp,g.surjective.range_comp]

/-- The two retained pieces in the source, with the intervening region
omitted. The cap and the annulus are disjoint before projection. -/
structure NestedCut where
  outer : 𝕋₁ × I → StandardDisk
  inner : StandardDisk → StandardDisk
  ann : IsEmbedding outer
  cap : IsEmbedding inner
  apart : Disjoint (range outer) (range inner)
  rim : ∀ s, outer (s,0) = diskBoundary s

namespace NestedCut

variable (K : NestedCut)

def big (s : 𝕋₁) := K.outer (s,1)
def small := K.inner ∘ diskBoundary

theorem big_sub : range K.big ⊆ range K.outer := by
  rintro _ ⟨s,rfl⟩
  exact ⟨(s,1),rfl⟩

theorem small_sub : range K.small ⊆ range K.inner := by
  rintro _ ⟨s,rfl⟩
  exact ⟨diskBoundary s,rfl⟩

theorem nested_splice {f : StandardDisk → X} (cf : Continuous f)
    (same : range (f ∘ K.big) = range (f ∘ K.small))
    (pair : ∀ p q, p ≠ q → f p = f q →
      (p ∈ range K.big ∧ q ∈ range K.small) ∨
      (p ∈ range K.small ∧ q ∈ range K.big)) :
    ∃ E : StandardDisk → X, IsClosedEmbedding E ∧
      (∀ s, E (diskBoundary s) = f (diskBoundary s)) ∧
      range E = f '' (range K.outer ∪ range K.inner) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → ∃ p : StandardDisk, ‖p.val‖ < 1 ∧ f p = E z := by
  have sep := Set.disjoint_left.mp K.apart
  have a : IsEmbedding (f ∘ K.outer) := by
    refine ((cf.comp K.ann.continuous).isClosedEmbedding ?_).isEmbedding
    intro p q eq
    apply K.ann.injective
    by_contra ne
    rcases pair _ _ ne eq with ⟨_,h⟩ | ⟨h,_⟩
    · exact sep (mem_range_self q) (K.small_sub h)
    exact sep (mem_range_self p) (K.small_sub h)
  have d : IsEmbedding (f ∘ K.inner) := by
    refine ((cf.comp K.cap.continuous).isClosedEmbedding ?_).isEmbedding
    intro p q eq
    apply K.cap.injective
    by_contra ne
    rcases pair _ _ ne eq with ⟨h,_⟩ | ⟨_,h⟩
    · exact sep (K.big_sub h) (mem_range_self p)
    exact sep (K.big_sub h) (mem_range_self q)
  have out (z : StandardDisk) (hz : ‖z.val‖ < 1) : (f ∘ K.inner) z ∉ range (f ∘ K.outer) := by
    rintro ⟨p,eq⟩
    have ne : K.outer p ≠ K.inner z := fun e => sep (mem_range_self p) ⟨z,e.symm⟩
    rcases pair _ _ ne eq with ⟨_,⟨s,es⟩⟩ | ⟨h,_⟩
    · have samez : diskBoundary s = z := K.cap.injective es
      rw [← samez,diskBoundary,diskPoint_norm] at hz
      simp at hz
    exact sep (mem_range_self p) (K.small_sub h)
  obtain ⟨E,he,bd,im⟩ := splice_cap a d same out
  have boundary (s : 𝕋₁) : E (diskBoundary s) = f (diskBoundary s) := by
    rw [bd,comp_apply,K.rim]
  rw [range_comp,range_comp,← image_union] at im
  refine ⟨E,he,boundary,im,?_⟩
  intro z hz
  obtain ⟨p,_,ep⟩ := (show E z ∈ f '' (range K.outer ∪ range K.inner) by
    rw [← im]; exact mem_range_self z)
  refine ⟨p,?_,ep⟩
  obtain ⟨⟨s,r⟩,rfl⟩ := diskPoint_surjective p
  by_cases e : r = 0
  · subst r
    have eq : diskBoundary s = z := he.injective ((boundary s).trans ep)
    rw [← eq,diskBoundary,diskPoint_norm] at hz
    simp at hz
  rw [diskPoint_norm]
  exact sub_lt_self _ (r.property.1.lt_of_ne (fun h => e (Subtype.ext h.symm)))

end NestedCut

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [T2Space X] in
/-- The other point of a two-point fiber varies continuously. To test
whether the mate lies in a prescribed open set, separate the two points
upstairs and use openness of the projection. -/
theorem double_deck {q : Y → X} (cov : IsCoveringMap q)
    (two : ∀ x, ∃! y, x ≠ y ∧ q x = q y) :
    ∃ τ : Y ≃ₜ Y, Involutive τ ∧ (∀ y, τ y ≠ y) ∧
      ∀ x y, q x = q y ↔ x = y ∨ τ x = y := by
  let t (x : Y) := (two x).exists.choose
  have prop (x : Y) : x ≠ t x ∧ q x = q (t x) := (two x).exists.choose_spec
  have other (x y : Y) (ne : x ≠ y) (eq : q x = q y) : t x = y :=
    (two x).unique (prop x) ⟨ne,eq⟩
  have inv : Involutive t := fun x => other _ _ (prop x).1.symm (prop x).2.symm
  have cont : Continuous t := by
    rw [continuous_def]
    intro U hu
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨W,V,hw,hv,xw,txv,apart⟩ := t2_separation (prop x).1
    refine ⟨W ∩ q ⁻¹' (q '' (V ∩ U)),?_,
      hw.inter ((cov.isOpenMap _ (hv.inter hu)).preimage cov.continuous),
      xw, t x, ⟨txv,hx⟩,(prop x).2.symm⟩
    rintro y ⟨yw,z,⟨zv,zu⟩,ez⟩
    have ne : y ≠ z := fun e => Set.disjoint_left.mp apart yw (e.symm ▸ zv)
    rw [mem_preimage,other y z ne ez.symm]
    exact zu
  let τ : Y ≃ₜ Y := ⟨⟨t,t,inv,inv⟩,cont,cont⟩
  refine ⟨τ,inv,fun x => (prop x).1.symm,?_⟩
  intro x y
  constructor
  · intro e
    exact or_iff_not_imp_left.mpr (fun ne => other x y ne e)
  rintro (rfl | rfl)
  · rfl
  exact (prop x).2

omit [T2Space Y] in
theorem exchange_half {A B : Set Y} {t : Y → Y} (ct : Continuous t)
    (ca : IsClosed A) (cb : IsClosed B) (pa : IsPreconnected A)
    (disj : Disjoint A B) (stable : MapsTo t A (A ∪ B))
    (cross : ∃ x ∈ A, t x ∈ B) : MapsTo t A B := by
  obtain ⟨x,hx,tx⟩ := cross
  have inc : t '' A ⊆ A ∪ B := image_subset_iff.mpr stable
  intro y hy
  rcases stable hy with h | h
  · obtain ⟨z,_,za,zb⟩ := isPreconnected_closed_iff.mp
      (pa.image t ct.continuousOn) A B ca cb inc
      ⟨t y,mem_image_of_mem t hy,h⟩ ⟨t x,mem_image_of_mem t hx,tx⟩
    exact (Set.disjoint_left.mp disj za zb).elim
  exact h

/-- When the projected double locus is one connected curve, the
cross-pair required for the descent theorem exists automatically. -/
theorem NestedCut.cross_of_preconnected (K : NestedCut) {f : StandardDisk → X}
    (cf : Continuous f) (conn : IsPreconnected (f '' (range K.big ∪ range K.small))) :
    ∃ s t, f (K.big s) = f (K.small t) := by
  have a : Continuous (f ∘ K.big) :=
    cf.comp (K.ann.continuous.comp (continuous_id.prodMk continuous_const))
  have b : Continuous (f ∘ K.small) :=
    cf.comp (K.cap.continuous.comp boundary_emb.continuous)
  rw [image_union,← range_comp,← range_comp] at conn
  obtain ⟨_,_,⟨s,es⟩,⟨t,et⟩⟩ := isPreconnected_closed_iff.mp conn
    _ _ (isCompact_range a).isClosed (isCompact_range b).isClosed
    (Set.Subset.refl _) ⟨_,Or.inl (mem_range_self 0),mem_range_self 0⟩
      ⟨_,Or.inr (mem_range_self 0),mem_range_self 0⟩
  exact ⟨s,t,es.trans et.symm⟩

/-- Resolve one nested pair in the projection of an embedded disk.
The source double locus is exactly the union of the cut circles. It
suffices to know that one pair of distinct lifts joins the circles. -/
theorem NestedCut.double_descent (K : NestedCut) {q : Y → X}
    (cov : IsCoveringMap q) (two : ∀ x, ∃! y, x ≠ y ∧ q x = q y)
    {D : StandardDisk → Y} (hd : IsEmbedding D)
    (locus : ∀ p, (∃ z, p ≠ z ∧ q (D p) = q (D z)) ↔
      p ∈ range K.big ∪ range K.small)
    (cross : ∃ s t, q (D (K.big s)) = q (D (K.small t))) :
    ∃ E : StandardDisk → X, IsClosedEmbedding E ∧
      (∀ s, E (diskBoundary s) = q (D (diskBoundary s))) ∧
      range E = (q ∘ D) '' (range K.outer ∪ range K.inner) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → ∃ p : StandardDisk, ‖p.val‖ < 1 ∧ q (D p) = E z := by
  obtain ⟨τ,inv,_,fib⟩ := double_deck cov two
  have proj (x) : q (τ x) = q x := ((fib x (τ x)).mpr (Or.inr rfl)).symm
  have other {p z} (ne : p ≠ z) (e : q (D p) = q (D z)) : τ (D p) = D z :=
    ((fib _ _).mp e).resolve_left (fun h => ne (hd.injective h))
  let A := range (D ∘ K.big)
  let B := range (D ∘ K.small)
  have ca : Continuous (D ∘ K.big) := hd.continuous.comp
    (K.ann.continuous.comp (continuous_id.prodMk continuous_const))
  have cb : Continuous (D ∘ K.small) := hd.continuous.comp
    (K.cap.continuous.comp boundary_emb.continuous)
  have ma (p) : D p ∈ A ↔ p ∈ range K.big := by
    unfold A
    rw [range_comp]
    exact hd.injective.mem_set_image
  have mb (p) : D p ∈ B ↔ p ∈ range K.small := by
    unfold B
    rw [range_comp]
    exact hd.injective.mem_set_image
  have disj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ h
    exact Set.disjoint_left.mp K.apart (K.big_sub (mem_range_self s))
      (K.small_sub ((mb _).mp h))
  have stable : MapsTo τ (A ∪ B) (A ∪ B) := by
    have step (p) (hp : p ∈ range K.big ∪ range K.small) : τ (D p) ∈ A ∪ B := by
      obtain ⟨z,ne,e⟩ := (locus p).mpr hp
      rw [other ne e,mem_union,ma,mb]
      exact (locus z).mp ⟨p,ne.symm,e.symm⟩
    rintro _ (⟨s,rfl⟩ | ⟨s,rfl⟩)
    · exact step _ (Or.inl (mem_range_self s))
    · exact step _ (Or.inr (mem_range_self s))
  obtain ⟨s,t,e⟩ := cross
  have sA : D (K.big s) ∈ A := (ma _).mpr (mem_range_self s)
  have tB : D (K.small t) ∈ B := (mb _).mpr (mem_range_self t)
  have st : τ (D (K.big s)) = D (K.small t) := other
    (fun h => Set.disjoint_left.mp disj sA (h.symm ▸ tB)) e
  have ab : MapsTo τ A B := exchange_half τ.continuous (isCompact_range ca).isClosed
    (isCompact_range cb).isClosed (isPreconnected_range ca) disj
    (fun _ hx => stable (Or.inl hx)) ⟨_,sA,by rw [st]; exact tB⟩
  have ba : MapsTo τ B A := exchange_half τ.continuous (isCompact_range cb).isClosed
    (isCompact_range ca).isClosed (isPreconnected_range cb) disj.symm
    (fun _ hx => by rw [union_comm]; exact stable (Or.inr hx))
    ⟨_,tB,by rw [← st,inv]; exact sA⟩
  apply K.nested_splice (cov.continuous.comp hd.continuous)
  · apply Set.Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      obtain ⟨v,ev⟩ := ab ((ma _).mpr (mem_range_self u))
      exact ⟨v,(congrArg q ev).trans (proj _)⟩
    · rintro _ ⟨u,rfl⟩
      obtain ⟨v,ev⟩ := ba ((mb _).mpr (mem_range_self u))
      exact ⟨v,(congrArg q ev).trans (proj _)⟩
  intro p z ne eq
  have swap := other ne eq
  rcases (locus p).mp ⟨z,ne,eq⟩ with hp | hp
  · exact Or.inl ⟨hp,(mb _).mp (swap ▸ ab ((ma _).mpr hp))⟩
  exact Or.inr ⟨hp,(ma _).mp (swap ▸ ba ((mb _).mpr hp))⟩

end
end WeakSakuma

end

section
/-! ## Barycentric -/

/-!
# A compact neighborhood of a full subcomplex

Use geometric realizations in standard barycentric coordinates. In a finite
complex K, the full subcomplex on S consists of the points supported in S.
The block of points of mass at least one half on S strongly deformation
retracts onto this subcomplex. No manifold property of K or its block is
asserted here.
-/

namespace WeakSakuma.Tower
open Set Function Topology unitInterval
noncomputable section

/-- A finite geometric complex in standard barycentric coordinates,
described by closure under passage to points of the same simplex. -/
structure Complex (V : Type) [Fintype V] where
  points : Set (V → ℝ)
  nonneg : ∀ x ∈ points, ∀ i, 0 ≤ x i
  total : ∀ x ∈ points, ∑ i, x i = 1
  face : ∀ x ∈ points, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i = 1) →
    (∀ i, x i = 0 → y i = 0) → y ∈ points

namespace Complex

variable {V : Type} [Fintype V] (K : Complex V) (S : Finset V)

def mass (S : Finset V) (x : V → ℝ) : ℝ := ∑ i ∈ S, x i

def core : Set (V → ℝ) := K.points ∩ {x | ∀ i ∉ S, x i = 0}

def block : Set (V → ℝ) := K.points ∩ {x | 1 / 2 ≤ mass S x}

omit [Fintype V] in
theorem mass_continuous : Continuous (mass S) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem mass_one {x : V → ℝ} (h : x ∈ K.core S) : mass S x = 1 :=
  (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => h.2 i hi)).trans (K.total x h.1)

theorem core_subset : K.core S ⊆ K.block S := by
  intro x hx
  refine ⟨hx.1,show 1 / 2 ≤ mass S x from ?_⟩
  rw [K.mass_one S hx]
  norm_num

theorem neighborhood {x : V → ℝ} (h : x ∈ K.core S) : K.block S ∈ 𝓝[K.points] x := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  have op : IsOpen {x | 1/2 < mass S x} := isOpen_lt continuous_const (mass_continuous _)
  refine ⟨_,op.mem_nhds ?_,fun y hy => ⟨hy.2,(show 1 / 2 < mass S y from hy.1).le⟩⟩
  change 1 / 2 < mass S x
  rw [K.mass_one S h]
  norm_num

/-- Compactness follows from the finite collection of possible supports. -/
theorem compact : IsCompact K.points := by
  classical
  let faces := {s : Set V // ∃ x ∈ K.points, ∀ i, i ∈ s ↔ x i ≠ 0}
  let F (s : faces) : Set (V → ℝ) :=
    {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ {x | ∑ i, x i = 1} ∩
      ⋂ i ∈ (s.val)ᶜ, {x | x i = 0}
  have eq : K.points = ⋃ s, F s := by
    ext x
    constructor
    · intro hx
      apply mem_iUnion.mpr
      refine ⟨⟨{i | x i ≠ 0},x,hx,fun _ => Iff.rfl⟩,
        ⟨fun i => ⟨K.nonneg x hx i,?_⟩,K.total x hx⟩,?_⟩
      · exact (Finset.single_le_sum (f := x) (fun j _ => K.nonneg x hx j)
          (Finset.mem_univ i)).trans_eq (K.total x hx)
      · exact mem_iInter₂.mpr fun _ hi => not_not.mp hi
    · intro hx
      obtain ⟨s,⟨bound,total⟩,off⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,supp⟩ := s.property
      exact K.face y hy x (fun i => (bound i).1) total (fun i hi =>
        mem_iInter₂.mp off i (fun h => (supp i).mp h hi))
  rw [eq]
  apply isCompact_iUnion
  intro s
  have closed : IsClosed {x : V → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (mass_continuous Finset.univ) continuous_const
  exact ((isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right closed).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)

theorem block_compact : IsCompact (K.block S) :=
  K.compact.inter_right (isClosed_le continuous_const (mass_continuous S))

theorem core_compact : IsCompact (K.core S) := by
  have eq : K.core S = K.points ∩ ⋂ i ∉ S, {x | x i = 0} := by
    ext
    simp [core]
  rw [eq]
  exact K.compact.inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

theorem mass_pos {x : V → ℝ} (h : x ∈ K.block S) : 0 < mass S x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) h.2

variable [DecidableEq V]

/-- Normalize the retained coordinates and discard the others. -/
def retain (S : Finset V) (x : V → ℝ) (i : V) : ℝ :=
  if i ∈ S then x i / mass S x else 0

theorem retain_nonneg {x : V → ℝ} (h : x ∈ K.block S) (i : V) :
    0 ≤ retain S x i := by
  unfold retain
  split
  · exact div_nonneg (K.nonneg x h.1 i) (K.mass_pos S h).le
  · exact le_rfl

omit [Fintype V] in
theorem retain_zero {x : V → ℝ} (i : V) (h : x i = 0) : retain S x i = 0 := by
  simp [retain,h]

theorem retain_total {x : V → ℝ} (h : x ∈ K.block S) : ∑ i, retain S x i = 1 := by
  unfold retain
  rw [Finset.sum_ite_mem,Finset.univ_inter]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (K.mass_pos S h).ne'

theorem retain_core {x : V → ℝ} (h : x ∈ K.block S) : retain S x ∈ K.core S := by
  refine ⟨K.face x h.1 _ (K.retain_nonneg S h) (K.retain_total S h)
    (fun i hi => retain_zero S i hi),?_⟩
  intro i hi
  simp [retain,hi]

theorem retain_fixed {x : V → ℝ} (h : x ∈ K.core S) : retain S x = x := by
  funext i
  by_cases hi : i ∈ S
  · simp [retain,hi,K.mass_one S h]
  · simp [retain,hi,h.2 i hi]

/-- The straight line to the retraction stays in the point's simplex. -/
def slide (S : Finset V) (t : I) (x : V → ℝ) (i : V) : ℝ :=
  (1-t.val) * x i + t.val * retain S x i

omit [Fintype V] in
theorem slide_total (s : Finset V) (t : I) (x : V → ℝ) :
    ∑ i ∈ s, slide S t x i =
      (1-t.val) * (∑ i ∈ s, x i) + t.val * (∑ i ∈ s, retain S x i) := by
  simp only [slide,Finset.sum_add_distrib,Finset.mul_sum]

theorem slide_block {x : V → ℝ} (h : x ∈ K.block S) (t : I) :
    slide S t x ∈ K.block S := by
  have ht := sub_nonneg.mpr t.property.2
  constructor
  · apply K.face x h.1
    · intro i
      exact add_nonneg (mul_nonneg ht (K.nonneg x h.1 i))
        (mul_nonneg t.property.1 (K.retain_nonneg S h i))
    · rw [slide_total,K.retain_total S h,K.total x h.1]
      ring
    · intro i hi
      simp [slide,hi,retain_zero S i hi]
  · change 1 / 2 ≤ ∑ i ∈ S, slide S t x i
    rw [slide_total]
    change 1 / 2 ≤ (1-t.val) * mass S x + t.val * mass S (retain S x)
    rw [K.mass_one S (K.retain_core S h)]
    have hh : 1 / 2 ≤ mass S x := h.2
    linarith [mul_le_mul_of_nonneg_left hh ht,t.property.1]

theorem slide_continuous :
    Continuous (fun z : I × K.block S => slide S z.1 z.2.val) := by
  have ct : Continuous (fun z : I × K.block S => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have cx : Continuous (fun z : I × K.block S => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  apply continuous_pi
  intro i
  have ci := (continuous_apply i).comp cx
  have cr : Continuous (fun z : I × K.block S => retain S z.2.val i) := by
    by_cases hi : i ∈ S
    · simp only [retain,if_pos hi]
      exact ci.div₀ ((mass_continuous S).comp cx)
        (fun z => (K.mass_pos S z.2.property).ne')
    · simp only [retain,if_neg hi]
      exact continuous_const
  exact ((continuous_const.sub ct).mul ci).add (ct.mul cr)

/-- The actual deformation on the closed half-mass neighborhood. -/
def thickening : Thickening (K.core S) (K.block S) where
  i := inclusion (K.core_subset S)
  emb := IsEmbedding.inclusion _
  H := ⟨fun z => ⟨slide S z.1 z.2.val,K.slide_block S z.2.property z.1⟩,
    (K.slide_continuous S).subtype_mk _⟩
  start x := by
    apply Subtype.ext
    change slide S 0 x.val = x.val
    funext i
    simp [slide]
  finish x := by
    refine ⟨⟨_,K.retain_core S x.property⟩,Subtype.ext ?_⟩
    change retain S x.val = slide S 1 x.val
    funext i
    simp [slide]
  fixed t x := by
    apply Subtype.ext
    change slide S t x.val = x.val
    funext i
    rw [slide,K.retain_fixed S x.property]
    ring

/-- Supply an identification with an existing stage, such as the
terminal disk image of the double-cover tower. -/
def thickeningOf {X : Type} [TopologicalSpace X] (e : X ≃ₜ (K.core S)) :
    Thickening X (K.block S) where
  i := (K.thickening S).i ∘ e
  emb := (K.thickening S).emb.comp e.isEmbedding
  H := (K.thickening S).H
  start := (K.thickening S).start
  finish y := by
    obtain ⟨x,hx⟩ := (K.thickening S).finish y
    exact ⟨e.symm x,(congrArg (K.thickening S).i (e.apply_symm_apply x)).trans hx⟩
  fixed t x := (K.thickening S).fixed t (e x)

end Complex

end
end WeakSakuma.Tower

end

section
/-! ## TowerProjection -/

/-!
# Projection to the original disk image

Every image tower has a continuous projection to the initial stage. On
the image of any compact original triangle this map is a homeomorphism,
including when the original affine map collapses the triangle.
-/

namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type*} [TopologicalSpace D] {A B C : Stage D}
  {s : Set D} {m n : ℕ} {good : Stage D → Prop}
  {rule : ∀ S : Stage D, ConnectedCover S.X → Prop}

structure Projection (A B : Stage D) where
  q : B.X → A.X
  cont : Continuous q
  proj : ∀ x, q (B.f x) = A.f x

theorem Chain.projects (t : Chain (Move good rule) A B m) : Nonempty (Projection A B) := by
  induction t with
  | nil => exact ⟨⟨id,continuous_id,fun _ => rfl⟩⟩
  | cons h _ ih =>
    obtain ⟨_,_,p,_,j,cj,_,lift⟩ := h
    obtain ⟨r⟩ := ih
    refine ⟨⟨p.q ∘ j ∘ r.q,p.cov.continuous.comp (cj.comp r.cont),?_⟩⟩
    intro x
    exact (congrArg (p.q ∘ j) (r.proj x)).trans (lift x)

theorem Chain.projects_image (t : Chain (Move good rule) (imageStage A) B m) :
    Nonempty (Projection A B) := by
  obtain ⟨r⟩ := t.projects
  exact ⟨⟨Subtype.val ∘ r.q,continuous_subtype_val.comp r.cont,
    fun x => congrArg Subtype.val (r.proj x)⟩⟩

namespace Projection

variable (r : Projection A B)

include r in
theorem down {x y : D} (h : B.f x = B.f y) : A.f x = A.f y :=
  (r.proj x).symm.trans ((congrArg r.q h).trans (r.proj y))

include r in
theorem injOn (inj : InjOn A.f s) : InjOn B.f s :=
  fun _ hx _ hy eq => inj hx hy (r.down eq)

include r in
theorem avoids {v : Set D} (dis : Disjoint (A.f '' s) (A.f '' v)) :
    Disjoint (B.f '' s) (B.f '' v) := by
  rw [Set.disjoint_left] at *
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact dis ⟨x,hx,rfl⟩ ⟨y,hy,r.down eq⟩

/-- On a compact piece where no identifications split, the projection
is a homeomorphism onto the original image of that piece. -/
theorem restriction (compact : IsCompact s)
    (same : ∀ x ∈ s, ∀ y ∈ s, A.f x = A.f y → B.f x = B.f y) :
    ∃ e : (B.f '' s) ≃ₜ (A.f '' s), ∀ z, (e z).val = r.q z.val := by
  haveI : CompactSpace (B.f '' s) := isCompact_iff_compactSpace.mp (compact.image B.cf)
  have maps : MapsTo r.q (B.f '' s) (A.f '' s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(r.proj x).symm⟩
  let q := maps.restrict _ _ _
  have bij : Bijective q := by
    constructor
    · rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩ eq
      apply Subtype.ext
      apply same x hx y hy
      have eq' : r.q (B.f x) = r.q (B.f y) := congrArg Subtype.val eq
      rwa [r.proj,r.proj] at eq'
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨_,x,hx,rfl⟩,Subtype.ext (r.proj x)⟩
  let e := Equiv.ofBijective q bij
  have ce : Continuous e := r.cont.restrict maps
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem boundary (compact : IsCompact s) (inj : InjOn A.f s) :
    ∃ e : (B.f '' s) ≃ₜ (A.f '' s), ∀ z, (e z).val = r.q z.val :=
  r.restriction compact (fun _ hx _ hy h => congrArg B.f (inj hx hy h))

end Projection

theorem Chain.track_full {ι : Type*} {P : ι → Set (D × D)}
    (t : Chain (Move Full rule) A B m)
    (conn : ∀ i, IsPreconnected (P i)) (tr : Tracks P A) : Tracks P B := by
  induction t with
  | nil => exact tr
  | cons h _ ih =>
    obtain ⟨ga,_,p,_,j,cj,inj,lift⟩ := h
    exact ih (tr.up conn {
      E := p.E
      q := p.q
      cover := p.cov
      j := j
      cj := cj
      inj := inj
      lift := lift
      obstruction := no_section_deforms ga.deforms p })

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A diagonal pair witnesses survival of the coincidence piece of the
triangle with itself. Hence the entire piece survives. -/
theorem Chain.same_cell (t : Chain (Move Full rule) (imageStage A) B m)
    (c : Charts A n V W) (i : Fin n) :
    ∀ x ∈ c.chart i '' c.cell i, ∀ y ∈ c.chart i '' c.cell i,
      A.f x = A.f y → B.f x = B.f y := by
  intro x hx y hy eq
  have tr := t.track_full c.restrict.connected (tracks_initial _ _ c.restrict.cover)
  exact tr.whole (i,i) ⟨(x,x),⟨hx,hx,rfl⟩,rfl⟩ (x,y) ⟨hx,hy,Subtype.ext eq⟩

theorem Chain.triangles (t : Chain (Move Full rule) (imageStage A) B m)
    (c : Charts A n V W) (compact : ∀ i, IsCompact (c.cell i)) :
    ∃ r : Projection A B, ∀ i,
      ∃ e : (B.f '' (c.chart i '' c.cell i)) ≃ₜ (A.f '' (c.chart i '' c.cell i)),
        ∀ z, (e z).val = r.q z.val := by
  obtain ⟨r⟩ := t.projects_image
  exact ⟨r,fun i => r.restriction ((compact i).image_of_continuousOn (c.cont i))
    (t.same_cell c i)⟩

end
end WeakSakuma.Tower

end

section
/-! ## TerminalCover -/

/-!
# Terminal neighborhood with no connected double cover

Apply the double-cover construction to the transition function associated
to an arbitrary simplicial cocycle. The stopping condition on the tower
therefore gives the hypothesis in the finite chain computation.
-/

namespace WeakSakuma.Terminal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]

/-- Star overlaps turn an edge cocycle into a transition function.
The absence of connected two-sheeted covers supplies its potential. -/
theorem star_exact (S : Skeleton) (U : Fin S.v → Set X)
    (op : ∀ i, IsOpen (U i)) (conn : ∀ i, IsPreconnected (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (nerve : S.Nerve U)
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) : S.AllExact :=
  S.nerve_exact U nerve (fun k diag cocycle =>
    exact_of_no_two U op conn cov k diag cocycle stop)

theorem terminal_cover_cut (N : Level) (h : N.Geometry) (U : Fin N.sk.v → Set X)
    (op : ∀ i, IsOpen (U i)) (conn : ∀ i, IsPreconnected (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (nerve : N.sk.Nerve U)
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two)
    (b : Fin N.c) (C : (N.surface b).Cut) :
    C.n = 2 ∧ ∀ i, (C.pieces i).chi = 1 :=
  terminal_cut N h (star_exact N.sk U op conn cov nerve stop) b C

end WeakSakuma.Terminal

end

section
/-! ## FixedPoint -/

/-!
# Fixed points of circle maps

Two lifts with distinct integer displacements have difference changing
by at least one full period. The intermediate value theorem then gives
a coincidence in the circle. Comparing with the identity forces every
fixed-point-free circle map to have degree one.
-/

namespace WeakSakuma

theorem hits_integer {d : I → ℝ} (c : Continuous d) {s t : I}
    (gap : d s + 1 ≤ d t) : ∃ x : I, ∃ k : ℤ, d x = k := by
  have lo : d s ≤ (⌊d t⌋ : ℝ) := by linarith [Int.lt_floor_add_one (d t)]
  obtain ⟨x, hx⟩ := intermediate_value_univ s t c ⟨lo, Int.floor_le (d t)⟩
  exact ⟨x, ⌊d t⌋, hx⟩

theorem circle_coincidence_of_degree_ne {a b : I → ℝ} {n m : ℤ}
    (ca : Continuous a) (cb : Continuous b)
    (ea : a 1 = a 0 + n) (eb : b 1 = b 0 + m) (hne : n ≠ m) :
    ∃ t, modOne (a t) = modOne (b t) := by
  have h : ∃ x : I, ∃ k : ℤ, a x - b x = k := by
    rcases lt_or_gt_of_ne hne with hnm|hmn
    · have step : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      apply hits_integer (d := fun t => a t - b t) (ca.sub cb) (s := 1) (t := 0)
      linarith
    · have step : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      apply hits_integer (d := fun t => a t - b t) (ca.sub cb) (s := 0) (t := 1)
      linarith
  obtain ⟨x, k, hk⟩ := h
  exact ⟨x, by rw [sub_eq_iff_eq_add'.mp hk, modOne_add, modOne_integer, add_zero]⟩

theorem circle_fixed_of_degree_ne_one (f : T → T) {a : I → ℝ} {n : ℤ}
    (ca : Continuous a) (ha : ∀ t, modOne (a t) = f (modOne t.val))
    (ea : a 1 = a 0 + n) (hn : n ≠ 1) : ∃ x, f x = x := by
  obtain ⟨t, ht⟩ := circle_coincidence_of_degree_ne (b := fun t => t.val)
    ca continuous_subtype_val ea (by simp) hn
  exact ⟨modOne t.val, (ha t).symm.trans ht⟩

theorem circle_fixed_of_reversing (f : T ≃ₜ T) {a : I → ℝ}
    (ca : Continuous a) (ha : ∀ t, modOne (a t) = f (modOne t.val))
    (ea : a 1 = a 0 - 1) : ∃ x, f x = x :=
  circle_fixed_of_degree_ne_one f (n := -1) ca ha
    (by simpa [sub_eq_add_neg] using ea) (by decide)

/-- In particular, the restriction of a fixed-point-free deck transformation to
an invariant parametrized circle has degree one. -/
theorem circle_lift_one_of_fixed_point_free (f : T → T)
    (cf : Continuous f) (h : ∀ x, f x ≠ x) :
    ∃ a : I → ℝ, Continuous a ∧ (∀ t, modOne (a t) = f (modOne t.val)) ∧
      a 1 = a 0 + 1 := by
  have one : modOne 1 = 0 := by simpa using modOne_integer 1
  obtain ⟨a, n, ca, ha, ea⟩ := circle_lift (fun t => f (modOne t.val))
    (cf.comp (modOne_cont.comp continuous_subtype_val)) (by simp [one])
  have hn : n = 1 := by
    by_contra ne
    obtain ⟨x, hx⟩ := circle_fixed_of_degree_ne_one f ca ha ea ne
    exact h x hx
  exact ⟨a, ca, ha, by simpa [hn] using ea⟩

section Deck
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace E]
  {p : E → X} {d : E → E}

/-- One fixed point would make the deck transformation equal to the
identity by uniqueness of lifts. -/
theorem deck_fixed_point_free (cov : IsCoveringMap p) (cd : Continuous d)
    (proj : ∀ x, p (d x) = p x) (ne : d ≠ id) (x : E) : d x ≠ x := by
  intro fixed
  exact ne (cov.eq_of_comp_eq cd continuous_id (funext proj) x fixed)

/-- On an invariant embedded circle, the restriction of a nonidentity
deck transformation of a connected cover has degree one. -/
theorem deck_circle_lift_one (cov : IsCoveringMap p) (cd : Continuous d)
    (proj : ∀ x, p (d x) = p x) (ne : d ≠ id)
    {j : T → E} (emb : Topology.IsEmbedding j)
    (inv : Set.MapsTo d (Set.range j) (Set.range j)) :
    ∃ a : I → ℝ, Continuous a ∧ (∀ t, j (modOne (a t)) = d (j (modOne t.val))) ∧
      a 1 = a 0 + 1 := by
  choose f hf using (fun t : T => inv (Set.mem_range_self t) :
    ∀ t : T, ∃ s : T, j s = d (j t))
  have cf : Continuous f := emb.isInducing.continuous_iff.mpr
    (show Continuous (j ∘ f) by
      rw [show j ∘ f = d ∘ j from funext hf]
      exact cd.comp emb.continuous)
  have free (t : T) : f t ≠ t := fun e => deck_fixed_point_free cov cd proj ne (j t)
    ((hf t).symm.trans (congrArg j e))
  obtain ⟨a, ca, ha, ea⟩ := circle_lift_one_of_fixed_point_free f cf free
  exact ⟨a, ca, fun t => (congrArg j (ha t)).trans (hf _), ea⟩

/-- Even for a parametrization with self-intersections, a deck map
acting by a reparametrization of degree different from one is trivial. -/
theorem deck_eq_id_of_degree_ne_one (cov : IsCoveringMap p) (cd : Continuous d)
    (proj : ∀ x, p (d x) = p x) {j : T → E}
    {a : I → ℝ} {n : ℤ} (ca : Continuous a)
    (ha : ∀ t, j (modOne (a t)) = d (j (modOne t.val)))
    (ea : a 1 = a 0 + n) (hn : n ≠ 1) : d = id := by
  obtain ⟨t, ht⟩ := circle_coincidence_of_degree_ne (b := fun t => t.val)
    ca continuous_subtype_val ea (by simp) hn
  exact cov.eq_of_comp_eq cd continuous_id (funext proj) (j (modOne t.val))
    ((ha t).symm.trans (congrArg j ht))

end Deck
end WeakSakuma

end

section
/-! ## Cylinder -/

/-!
# From a free contraction to a parametrized disk

The first coordinate traverses a genuine circle. The second runs
from the prescribed boundary to the center of the disk.
-/
namespace WeakSakuma
open Topology Set
noncomputable section

def turn (s : I) := modOne s.val

theorem turn_surjective : Function.Surjective turn := by
  intro x
  have hx : x ∈ QuotientAddGroup.mk '' Ico (0:ℝ) (0+1) := by
    rw [AddCircle.coe_image_Ico_eq]; exact mem_univ _
  obtain ⟨t,⟨lo,hi⟩,e⟩ := hx
  exact ⟨⟨t,lo,by simpa using hi.le⟩,e⟩

theorem normalized (t : I) : ∃ u : I, u.val < 1 ∧ turn u = turn t ∧
    (u = t ∨ (u = 0 ∧ t = 1)) := by
  rcases t.property.2.lt_or_eq with h|h
  · exact ⟨t,h,rfl,Or.inl rfl⟩
  have : t = 1 := Subtype.ext h
  subst t
  exact ⟨0,by simp,by simpa [turn] using (modOne_integer 1).symm,Or.inr ⟨rfl,rfl⟩⟩

theorem turn_identification {x y : I} (eq : turn x = turn y) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  obtain ⟨u,hu,eu,xu⟩ := normalized x
  obtain ⟨v,hv,ev,yv⟩ := normalized y
  have same : u = v := Subtype.ext
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (x := u.val) (y := v.val) ⟨u.property.1,by simpa using hu⟩
      ⟨v.property.1,by simpa using hv⟩).mp (eu.trans (eq.trans ev.symm)))
  subst v
  rcases xu with hx|⟨h0,hx⟩ <;> rcases yv with hy|⟨h1,hy⟩
  · exact Or.inl (hx.symm.trans hy)
  · exact Or.inr (Or.inl ⟨hx.symm.trans h1,hy⟩)
  · exact Or.inr (Or.inr ⟨hx,hy.symm.trans h0⟩)
  · exact Or.inl (hx.trans hy.symm)

theorem Fills.cylinder {X : Type*} [TopologicalSpace X] {C : T → X}
    (h : Fills (C ∘ turn)) :
    ∃ G : T × I → X, Continuous G ∧ (∀ s, G (s,0) = C s) ∧
      ∀ s, G (s,1) = G (0,1) := by
  obtain ⟨H,ch,z,o,e⟩ := h
  let f : C(I × I,T × I) :=
    ⟨fun p => (turn p.2,p.1), (modOne_cont.comp continuous_snd.subtype_val).prodMk continuous_fst⟩
  have sur : Function.Surjective f := by
    rintro ⟨s,r⟩
    obtain ⟨t,rfl⟩ := turn_surjective s
    exact ⟨(r,t),rfl⟩
  have q : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous sur
  let B : C(I × I,X) := ⟨H,ch⟩
  have fact : Function.FactorsThrough B f := by
    rintro ⟨a,t⟩ ⟨b,u⟩ eq
    have r : a = b := congrArg Prod.snd eq
    subst b
    rcases turn_identification (x := t) (y := u) (congrArg Prod.fst eq) with
      rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact e a
    · exact (e a).symm
  let G := q.lift B fact
  have desc (s t : I) : G (turn t,s) = H (s,t) :=
    DFunLike.congr_fun (q.lift_comp B fact) (s,t)
  refine ⟨G,G.continuous,?_,?_⟩
  · intro s
    obtain ⟨t,rfl⟩ := turn_surjective s
    exact (desc 0 t).trans (z t)
  intro s
  obtain ⟨t,rfl⟩ := turn_surjective s
  have h0 : turn 0 = 0 := modOne_zero
  rw [desc,o,← desc 1 0,h0]

end
end WeakSakuma

end

section
/-! ## Chart -/

/-!
# Using a chart defined only on the closed tube

The extension first clamps the maximum norm of each square fiber to
two. It need only be injective on the original domain. No extension
of the embedding beyond the tube and no existence theorem for a tube
are required here.
-/
namespace WeakSakuma.Radial
open Set Function
noncomputable section

theorem den_pos (p : Domain) : 0 < max 2 ‖p.2‖ :=
  (show (0:ℝ) < 2 by norm_num).trans_le (le_max_left _ _)

/-- Radial projection onto the closed tube, fixing its entire interior. -/
def clampTube (p : Domain) : ↥DoubleTube :=
  ⟨(p.1,(2 / max 2 ‖p.2‖) • p.2), by
    change ‖(2 / max 2 ‖p.2‖) • p.2‖ ≤ 2
    have nn : 0 ≤ 2 / max 2 ‖p.2‖ := div_nonneg (by norm_num) (den_pos p).le
    rw [norm_smul_of_nonneg nn]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) nn).trans_eq
      (div_mul_cancel₀ _ (den_pos p).ne')⟩

theorem clampTube_continuous : Continuous clampTube := by
  have den : Continuous (fun p : Domain => max 2 ‖p.2‖) :=
    continuous_const.max continuous_snd.norm
  have scale : Continuous (fun p : Domain => 2 / max 2 ‖p.2‖) :=
    continuous_const.div den (fun p => (den_pos p).ne')
  exact (continuous_fst.prodMk (scale.smul continuous_snd)).subtype_mk _

theorem clampTube_eq {p : Domain} (hp : p ∈ DoubleTube) : clampTube p = ⟨p,hp⟩ := by
  apply Subtype.ext
  change (p.1,(2 / max 2 ‖p.2‖) • p.2) = p
  rw [max_eq_left (show ‖p.2‖ ≤ 2 from hp), div_self (by norm_num : (2:ℝ) ≠ 0), one_smul]

variable {X : Type*} (f : ↥DoubleTube → X)

def extendChart : Domain → X := f ∘ clampTube

theorem extendChart_eq {p : Domain} (hp : p ∈ DoubleTube) :
    extendChart f p = f ⟨p,hp⟩ := by
  rw [extendChart,comp_apply,clampTube_eq hp]

theorem extendChart_continuous [TopologicalSpace X] (hc : Continuous f) :
    Continuous (extendChart f) :=
  hc.comp clampTube_continuous

theorem extendChart_inj (hi : Injective f) : InjOn (extendChart f) DoubleTube := by
  intro p hp q hq e
  rw [extendChart_eq f hp,extendChart_eq f hq] at e
  exact congrArg Subtype.val (hi e)

/-- Every subset of the original chart has the same image after clamping. -/
theorem extendChart_image {S : Set Domain} (h : S ⊆ DoubleTube) :
    extendChart f '' S = f '' (Subtype.val ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,h hp⟩,hp,(extendChart_eq f (h hp)).symm⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨p.val,hp,extendChart_eq f p.property⟩

theorem extendChart_open [TopologicalSpace X]
    (ho : IsOpen (f '' (Subtype.val ⁻¹' OpenDouble))) :
    IsOpen (extendChart f '' OpenDouble) := by
  rw [extendChart_image f (S := OpenDouble) (fun p hp => (show ‖p.2‖ < 2 from hp).le)]
  exact ho

end
end WeakSakuma.Radial

end

section
/-! ## Exterior -/

/-!
# The signed family forces a simple slope in the exterior

The chart is defined on a circle times a square of radius two. Its
restriction to the square of radius one is the tube under study. X can
be the one-point compactification of three-space. All contractions
take place in the complement of the core, with no initial restriction
on their distance from the core.
-/
namespace WeakSakuma
open Set Topology Radial
noncomputable section

def rim (s : T) : ℝ × ℝ := (square s).val

theorem rim_cont : Continuous rim := square.continuous.subtype_val

@[simp] theorem rim_norm (s : T) : ‖rim s‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right,rim] using (square s).property

theorem rim_inj : Function.Injective rim := fun _ _ h => square.injective (Subtype.ext h)

def angle (v : ℝ × ℝ) (hv : 0 < ‖v‖) : T :=
  square.symm ⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr hv.le),
      inv_mul_cancel₀ hv.ne']⟩

@[simp] theorem rim_angle (v : ℝ × ℝ) (hv : 0 < ‖v‖) :
    rim (angle v hv) = ‖v‖⁻¹ • v := by simp [rim,angle]

theorem angle_cont {v : I → ℝ × ℝ} (cv : Continuous v) (hv : ∀ t, 0 < ‖v t‖) :
    Continuous (fun t => angle (v t) (hv t)) :=
  square.symm.continuous.comp (((cv.norm.inv₀ (fun t => (hv t).ne')).smul cv).subtype_mk _)

variable {X : Type*} [TopologicalSpace X] {F : Domain → X}

/-- A loop in the punctured product tube. Its exterior contraction is
free, with no base point prescribed. -/
def ExteriorWinding (F : Domain → X) (n : ℤ) : Prop :=
  ∃ (u : I → Domain) (a : I → ℝ), Continuous u ∧ u 1 = u 0 ∧
    (∀ t, 0 < ‖(u t).2‖ ∧ ‖(u t).2‖ ≤ 1) ∧
    Continuous a ∧ (∀ t, modOne (a t) = (u t).1) ∧ a 1 = a 0 + n ∧
    ∃ v : I → ↥((core F)ᶜ), (∀ t, (v t).val = F (u t)) ∧ Fills v

/-- Repetitions of the same loop are allowed. -/
def TotalOne (F : Domain → X) : Prop :=
  ∃ ns : List ℤ, (∀ n ∈ ns, ExteriorWinding F n) ∧ ns.sum = 1

def boundaryMap (hi : InjOn F Tube) (p : Tor) : exterior F :=
  ⟨F (p.1,rim p.2),mem_exterior hi (p := (p.1,rim p.2)) (rim_norm _)⟩

theorem boundary_cont (cf : Continuous F) (hi : InjOn F Tube) :
    Continuous (boundaryMap hi) :=
  (cf.comp (continuous_fst.prodMk (rim_cont.comp continuous_snd))).subtype_mk _

omit [TopologicalSpace X] in
theorem boundary_inj (hi : InjOn F Tube) : Function.Injective (boundaryMap hi) := by
  intro p q h
  have eq : (p.1,rim p.2) = (q.1,rim q.2) :=
    hi (by simp [Tube]) (by simp [Tube]) (congrArg Subtype.val h)
  exact Prod.ext (congrArg (@Prod.fst T (ℝ × ℝ)) eq) (rim_inj (congrArg Prod.snd eq))

variable [T2Space X]

theorem fill_boundary (cf : Continuous F) (hi : InjOn F Tube) (ho : IsOpen (F '' OpenTube))
    {n : ℤ} (h : ExteriorWinding F n) :
    ∃ m : ℤ, Fills (boundaryMap hi ∘ torusLoop n m) := by
  obtain ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩ := h
  let y (t : I) := angle (u t).2 (hu t).1
  have cy : Continuous y := angle_cont cu.snd (fun t => (hu t).1)
  have ey : y 1 = y 0 := by
    have same : ∀ (x z : Domain) (px : 0 < ‖x.2‖) (pz : 0 < ‖z.2‖),
        x = z → angle x.2 px = angle z.2 pz := by
      rintro x z px pz rfl
      rfl
    exact same _ _ _ _ eu
  obtain ⟨b,m,cb,hb,mb⟩ := circle_lift y cy ey
  obtain ⟨r,cr,_,proj⟩ := exists_retraction F cf hi ho
  refine ⟨m,fill_standard (boundary_cont cf hi) ca cb na mb ?_⟩
  have eq : boundaryMap hi ∘ liftPair a b = r ∘ v := by
    funext t
    apply Subtype.ext
    have ev : v t = ⟨F (u t),mem_compl_core hi (hu t).1 (hu t).2⟩ := Subtype.ext (hv t)
    change F (modOne (a t),rim (modOne (b t))) = (r (v t)).val
    rw [ev,proj (u t) (hu t).1 (hu t).2,ha]
    have yy : modOne (b t) = y t := hb t
    rw [yy]
    exact congrArg (fun w => F ((u t).1,w)) (rim_angle _ _)
  rw [eq]
  exact fill.map cr

def slope (F : Domain → X) (m : ℤ) (s : T) := F (s,rim (m • s))

theorem slope_embedding (cf : Continuous F) (hi : InjOn F Tube) (m : ℤ) :
    IsClosedEmbedding (slope F m) := by
  have cont : Continuous (slope F m) :=
    cf.comp (continuous_id.prodMk (rim_cont.comp (continuous_id.const_smul m)))
  apply cont.isClosedEmbedding
  intro s t h
  exact congrArg Prod.fst (hi (x₁ := (s,rim (m • s))) (x₂ := (t,rim (m • t)))
    (by simp [Tube]) (by simp [Tube]) h)

/-- One simple boundary curve, together with a continuous exterior
filling on the cylinder whose last circle is collapsed. -/
theorem winding_one_slope (cf : Continuous F) (hi : InjOn F Tube)
    (ho : IsOpen (F '' OpenTube)) (total : TotalOne F) :
    ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧
      ∃ G : T × I → exterior F, Continuous G ∧ (∀ s, (G (s,0)).val = slope F m s) ∧
        ∀ s, G (s,1) = G (0,1) := by
  obtain ⟨ns,h,one⟩ := total
  obtain ⟨m,_,fill⟩ := simple_slope (boundary_cont cf hi) (boundary_inj hi) ns one
    (fun n hn => fill_boundary cf hi ho (h n hn))
  obtain ⟨G,cg,bd,cap⟩ := Fills.cylinder (C := boundaryMap hi ∘ twist m) fill
  exact ⟨m,slope_embedding cf hi m,G,cg,fun s => congrArg Subtype.val (bd s),cap⟩

end
end WeakSakuma

end

section
/-! ## Collar -/

/-!
# A continuous proper disk with an isolated embedded collar

The outer half of the parameter disk runs monotonically out of the
radius-one tube and has no double points. The inner half stays outside
the open tube of radius 3/2. The interior can still have self-intersections.
-/
namespace WeakSakuma
open Topology Set Radial
noncomputable section
variable {X : Type*} [TopologicalSpace X] {F : Domain → X}

def along (m : ℤ) (p : T × I) : Domain := (p.1,(1+p.2.val) • rim (m • p.1))

theorem along_norm (m : ℤ) (p : T × I) : ‖(along m p).2‖ = 1 + p.2.val := by
  simp only [along, norm_smul_of_nonneg (add_nonneg zero_le_one p.2.property.1),rim_norm,mul_one]

theorem along_injective (m : ℤ) : Function.Injective (along m) := by
  intro p q eq
  have h := congrArg (fun u : Domain => ‖u.2‖) eq
  change ‖(along m p).2‖ = ‖(along m q).2‖ at h
  rw [along_norm,along_norm] at h
  exact Prod.ext (congrArg (@Prod.fst T (ℝ × ℝ)) eq) (Subtype.ext (add_left_cancel h))

/-- Cylindrical parameters. Only the central circle is required to
collapse. No injectivity away from the collar is postulated. -/
structure Collared (F : Domain → X) (m : ℤ) (D : T × I → X) : Prop where
  cont : Continuous D
  boundary : ∀ s, D (s,0) = slope F m s
  center : ∀ s, D (s,1) = D (0,1)
  proper : ∀ p : T × I, p.2 ≠ 0 → D p ∉ F '' Tube
  strip : ∀ p : T × I, p.2.val ≤ 1/2 → D p = F (along m p)
  clear : ∀ p : T × I, 1/2 ≤ p.2.val → D p ∉ F '' {q | ‖q.2‖ < (3/2:ℝ)}
  isolated : ∀ p q : T × I, p.2.val < 1/2 → D p = D q → p = q

def advance (r : I) : I :=
  ⟨min (2*r.val) 1, le_min (mul_nonneg (by norm_num) r.property.1) zero_le_one,min_le_right _ _⟩

def delay (r : I) : I :=
  ⟨max 0 (2*r.val-1),le_max_left _ _,max_le zero_le_one (by linarith [r.property.2])⟩

theorem mk_collar (hi : InjOn F DoubleTube) (m : ℤ)
    (G : T × I → exterior F) (cg : Continuous G) (bd : ∀ s, (G (s,0)).val = slope F m s)
    (cap : ∀ s, G (s,1) = G (0,1))
    (H : I × exterior F → X) (ch : Continuous H)
    (out : ∀ t : I, 0 < t.val → ∀ x, H (t,x) ∉ F '' Tube)
    (edge : ∀ (t : I) (p : Domain), ‖p.2‖ = 1 → ∀ h : F p ∈ exterior F,
        H (t,⟨F p,h⟩) = F (p.1,(1+t.val/2) • p.2))
    (far : ∀ (t : I) x, H (t,x) ∉ F '' {p | ‖p.2‖ < 1+t.val/2}) :
    ∃ D, Collared F m D := by
  let D (p : T × I) := H (advance p.2,G (p.1,delay p.2))
  have strip (p : T × I) (small : p.2.val ≤ 1/2) : D p = F (along m p) := by
    have ds : delay p.2 = 0 := Subtype.ext (max_eq_left (by linarith : 2*p.2.val-1 ≤ 0))
    have rad : 1 + (advance p.2).val / 2 = 1 + p.2.val := by
      simp only [advance,min_eq_left (by linarith : 2*p.2.val ≤ 1)]
      ring
    let x : Domain := (p.1,rim (m • p.1))
    have hx : ‖x.2‖ = 1 := rim_norm _
    have gg : G (p.1,0) = ⟨F x,mem_exterior (unit_inj F hi) hx⟩ := Subtype.ext (bd p.1)
    unfold D
    rw [ds,gg,edge _ x hx,rad]
    rfl
  have clear (p : T × I) (big : 1/2 ≤ p.2.val) :
      D p ∉ F '' {q | ‖q.2‖ < (3/2:ℝ)} := by
    have eq : 1+(advance p.2).val / 2 = (3/2:ℝ) := by
      simp only [advance,min_eq_right (by linarith : 1 ≤ 2*p.2.val)]
      norm_num
    have h := far (advance p.2) (G (p.1,delay p.2))
    rw [eq] at h
    exact h
  refine ⟨D,?_,?_,?_,?_,strip,clear,?_⟩
  · have ca : Continuous advance := by unfold advance; fun_prop
    have cd : Continuous delay := by unfold delay; fun_prop
    exact ch.comp ((ca.comp continuous_snd).prodMk
      (cg.comp (continuous_fst.prodMk (cd.comp continuous_snd))))
  · intro s
    rw [strip _ (by norm_num)]
    simp [along,slope]
  · intro s
    have last : delay 1 = 1 := Subtype.ext (by norm_num [delay])
    simp only [D,last,cap s]
  · intro p ne
    have hp : 0 < p.2.val := p.2.property.1.lt_of_ne (fun e => ne (Subtype.ext e.symm))
    exact out (advance p.2) (lt_min (by positivity) zero_lt_one) _
  intro p q low eq
  rw [strip p low.le] at eq
  rcases lt_or_ge q.2.val (1/2) with l|l
  · rw [strip q l.le] at eq
    apply along_injective m
    apply hi _ _ eq
    · change ‖(along m p).2‖ ≤ 2
      rw [along_norm]
      linarith
    · change ‖(along m q).2‖ ≤ 2
      rw [along_norm]
      linarith
  exact (clear q l ⟨along m p,by simp only [mem_setOf_eq,along_norm]; linarith,eq⟩).elim

variable [T2Space X]

theorem winding_one_collar (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne F) :
    ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧ ∃ D, Collared F m D := by
  obtain ⟨m,inj,G,cg,bd,cap⟩ :=
    winding_one_slope cf (unit_inj F hi) (unit_open F cf hi ho) total
  obtain ⟨H,ch,_,out,edge,far⟩ := exists_push_clear F cf hi ho
  exact ⟨m,inj,mk_collar hi m G cg bd cap H ch out edge far⟩

end
end WeakSakuma

end

section
/-! ## Reduction -/

/-!
# Exact reduction of the signed condition to a single collared disk

A proper map is distinguished from an embedding. The equivalence below
does not require a loop theorem or a disk theorem.
-/
namespace WeakSakuma
open Topology Set Radial
noncomputable section
variable {X : Type*} [TopologicalSpace X] {F : Domain → X} {m : ℤ}

/-- The property of the standard closed disk which comes directly from
winding one. Every point of the outer half-annulus has a singleton fiber. -/
structure ProperMap (F : Domain → X) (m : ℤ) (f : StandardDisk → X) : Prop where
  cont : Continuous f
  boundary : ∀ s, f (diskBoundary s) = slope F m s
  proper : ∀ z, ‖z.val‖ < 1 → f z ∉ F '' Tube
  isolated : ∀ z w, 1/2 < ‖z.val‖ → f z = f w → z = w

theorem Collared.standard {D : T × I → X} (d : Collared F m D) :
    ∃ f : StandardDisk → X, ProperMap F m f ∧ ∀ p, f (diskPoint p) = D p := by
  let P : C(T × I, StandardDisk) := ⟨diskPoint,diskPoint_spans.1⟩
  let B : C(T × I,X) := ⟨D,d.cont⟩
  have q : IsQuotientMap P := P.continuous.isClosedMap.isQuotientMap P.continuous
    diskPoint_surjective
  have fact : Function.FactorsThrough B P := by
    intro p r he
    rcases (diskPoint_spans.2.2 p r).mp he with rfl|⟨hp,hr⟩
    · rfl
    obtain ⟨s,t⟩ := p
    obtain ⟨x,y⟩ := r
    change t = 1 at hp
    change y = 1 at hr
    subst t y
    exact (d.center s).trans (d.center x).symm
  let f := q.lift B fact
  have eq (p : T × I) : f (diskPoint p) = D p := DFunLike.congr_fun (q.lift_comp B fact) p
  refine ⟨f,⟨f.continuous,fun s => (eq (s,0)).trans (d.boundary s),?_,?_⟩,eq⟩
  · intro z
    obtain ⟨p,rfl⟩ := diskPoint_surjective z
    rw [diskPoint_norm,eq]
    intro h
    apply d.proper p
    intro t
    rw [t] at h
    simp at h
  intro z w
  obtain ⟨p,rfl⟩ := diskPoint_surjective z
  obtain ⟨r,rfl⟩ := diskPoint_surjective w
  rw [diskPoint_norm,eq,eq]
  intro h he
  exact congrArg diskPoint (d.isolated p r (by linarith) he)

theorem ProperMap.single {f : StandardDisk → X} (h : ProperMap F m f)
    (hi : InjOn F Tube) : ExteriorWinding F 1 := by
  let u (t : I) : Domain := (turn t,rim (m • turn t))
  have cu : Continuous u := by
    have ht : Continuous turn := modOne_cont.comp continuous_subtype_val
    exact ht.prodMk (rim_cont.comp (ht.const_smul m))
  have one : turn 1 = turn 0 := by simpa [turn] using modOne_integer 1
  have hu (t) : ‖(u t).2‖ = 1 := rim_norm _
  have good (s : T) (r : I) : f (diskPoint (s,r)) ∈ (core F)ᶜ := by
    by_cases e : r = 0
    · subst r
      change f (diskBoundary s) ∈ (core F)ᶜ
      rw [h.boundary]
      exact exterior_subset F (mem_exterior hi (p := (s,rim (m • s))) (rim_norm _))
    have pos : 0 < r.val := r.property.1.lt_of_ne (fun e' => e (Subtype.ext e'.symm))
    have clear := h.proper (diskPoint (s,r)) (by rw [diskPoint_norm]; dsimp; linarith)
    exact fun ⟨p,hp,eq⟩ => clear ⟨p, by
      change p.2 = 0 at hp
      simp [Tube,hp],eq⟩
  let G (z : I × I) : ↥((core F)ᶜ) :=
    ⟨f (diskPoint (turn z.2,z.1)),good _ _⟩
  have cG : Continuous G :=
    (h.cont.comp (diskPoint_spans.1.comp
      ((modOne_cont.comp continuous_snd.subtype_val).prodMk continuous_fst))).subtype_mk _
  refine ⟨u,Subtype.val,cu,by simp only [u,one],fun t => ⟨by rw [hu]; norm_num,(hu t).le⟩,
    continuous_subtype_val,fun _ => rfl,by simp,fun t => G (0,t),fun t => h.boundary (turn t),
    G,cG,fun _ => rfl,?_,?_⟩
  · intro t
    apply Subtype.ext
    exact congrArg f ((diskPoint_spans.2.2 (turn t,1) (turn 0,1)).mpr (Or.inr ⟨rfl,rfl⟩))
  intro s
  apply Subtype.ext
  simp only [G,one]

theorem total_of_single (h : ExteriorWinding F 1) : TotalOne F := by
  exact ⟨[1],by simpa using h, by simp⟩

variable [T2Space X]

/-- The compression question can be stated using exactly one simple
curve and a disk whose double points all lie away from its boundary. -/
theorem signed_iff_disk (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    TotalOne F ↔ ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧
      ∃ f : StandardDisk → X, ProperMap F m f := by
  constructor
  · intro total
    obtain ⟨m,emb,D,d⟩ := winding_one_collar cf hi ho total
    obtain ⟨f,hf,_⟩ := d.standard
    exact ⟨m,emb,f,hf⟩
  rintro ⟨m,_,f,h⟩
  exact total_of_single (h.single (unit_inj F hi))

theorem signed_iff_single (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) : TotalOne F ↔ ExteriorWinding F 1 := by
  refine ⟨?_,total_of_single⟩
  intro total
  obtain ⟨m,_,f,h⟩ := (signed_iff_disk cf hi ho).mp total
  exact h.single (unit_inj F hi)

/-- The version for a product chart supplied just on the closed tube. -/
theorem chart_iff_disk (j : ↥DoubleTube → X) (cj : Continuous j) (inj : Function.Injective j)
    (ho : IsOpen (j '' (Subtype.val ⁻¹' OpenDouble))) :
    TotalOne (extendChart j) ↔ ∃ m : ℤ, IsClosedEmbedding (slope (extendChart j) m) ∧
      ∃ f : StandardDisk → X, ProperMap (extendChart j) m f :=
  signed_iff_disk (extendChart_continuous j cj) (extendChart_inj j inj) (extendChart_open j ho)

/-- The remaining disk replacement problem is local to slopes on one
torus. This is a hypothesis in the next theorem, not an axiom. -/
def SlopeReplacement (F : Domain → X) : Prop :=
  ∀ (m : ℤ) (f : StandardDisk → X), ProperMap F m f →
    ∃ g : StandardDisk → X, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = f (diskBoundary s)) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → g z ∉ F '' Tube)

theorem core_disk_of_replacement (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne F) (replaceDisk : SlopeReplacement F) :
    ∃ g : StandardDisk → X, IsClosedEmbedding g ∧ ∀ s, g (diskBoundary s) = F (s,0) := by
  obtain ⟨m,_,f,h⟩ := (signed_iff_disk cf hi ho).mp total
  obtain ⟨d,hd,bd,proper⟩ := replaceDisk m f h
  have same : tubeBlock = Tube := by ext p; simp [tubeBlock,Tube,Metric.mem_closedBall]
  obtain ⟨g,hg,bg,_⟩ := standard_core_disk F rim m cf.continuousOn
    (by rw [same]; exact unit_inj F hi) rim_cont rim_norm hd.isEmbedding
    (fun s => (bd s).trans (h.boundary s)) (by rw [same]; exact proper)
  exact ⟨g,hg,bg⟩

end
end WeakSakuma

end

section
/-! ## TopCut -/

/-!
# From a finite disk to the cut at the final neighborhood

The tower is constructed on compact images only. The terminal conclusion
is universal over strong deformation retract neighborhoods and their
triangulation data. In particular no intermediate regular neighborhood is
needed to bound the number of ascents.
-/
namespace WeakSakuma
open Set Topology Tower Terminal
noncomputable section

/-- The combinatorial conclusion about every component and any cut
with the specified incidence counts and adjacency conditions. -/
def SphericalBoundary (N : Level) : Prop :=
  ∀ b : Fin N.c, (N.surface b).chi = 2 ∧
    ∀ C : (N.surface b).Cut, C.n = 2 ∧ ∀ i, (C.pieces i).chi = 1

/-- This hypothesis uses actual open stars in the given space. -/
structure StarData (Y : Type) [TopologicalSpace Y] (N : Level) where
  U : Fin N.sk.v → Set Y
  op : ∀ i, IsOpen (U i)
  conn : ∀ i, IsPreconnected (U i)
  cov : ∀ y, ∃ i, y ∈ U i
  nerve : N.sk.Nerve U

theorem boundary_of_stop {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (stop : ∀ p : ConnectedCover Y, ¬ p.Two)
    (N : Level) (h : N.Geometry) (d : StarData Y N) : SphericalBoundary N := by
  have ex := star_exact N.sk d.U d.op d.conn d.cov d.nerve stop
  exact fun b => ⟨N.boundary_chi h ex b, terminal_cut N h ex b⟩

/-- An intrinsic property of the terminal image. -/
def TerminalImage {D : Type} [TopologicalSpace D] (A : Stage D) : Prop :=
  (∀ p : ConnectedCover A.X, ¬ p.Two) ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y],
      Thickening A.X Y → ∀ N : Level, N.Geometry → StarData Y N → SphericalBoundary N

theorem terminal_image {D : Type} [TopologicalSpace D] {A : Stage D} (stop : ∀ p : ConnectedCover A.X, ¬ p.Two) :
    TerminalImage A := by
  refine ⟨stop,?_⟩
  intro Y _ _ _ thick N geom data
  exact boundary_of_stop (fun p two => stop (thick.pull p) (thick.pull_two p two)) N geom data

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {F : Radial.Domain → X} {m : ℤ} {f : StandardDisk → X}

def diskStage (h : ProperMap F m f) : Stage StandardDisk where
  X := X
  f := f
  cf := h.cont

theorem disk_contractible : ContractibleSpace StandardDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩

/-- Given a disk with n affine pieces, the lifted disk still has the same
singleton-fiber collar. The top image carries no connected double cover,
and in any triangulated thickening the boundary and cut counts follow. -/
theorem tower_to_cut (h : ProperMap F m f) {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W]
    (c : Charts (diskStage h) n V W) :
    ∃ (B : Stage StandardDisk) (j : ℕ),
      Chain (Move Full (fun _ p => p.Two)) (imageStage (diskStage h)) B j ∧
      Full B ∧ j ≤ n^2 ∧ TerminalImage B ∧
      (∀ z w, 1/2 < ‖z.val‖ → B.f z = B.f w → z = w) ∧
      ∃ q : B.X → X, Continuous q ∧ (∀ z, q (B.f z) = f z) ∧
        (∀ s, q (B.f (diskBoundary s)) = slope F m s) ∧
        ∀ z : StandardDisk, ‖z.val‖ < 1 → q (B.f z) ∉ F '' Radial.Tube := by
  letI : ContractibleSpace StandardDisk := disk_contractible
  obtain ⟨B,j,t,full,bound,stop⟩ := last_double_image c
  obtain ⟨r⟩ := t.projects_image
  exact ⟨B,j,t,full,bound,terminal_image stop,
    fun z w hz e => h.isolated z w hz (r.down e),r.q,r.cont,r.proj,
    fun s => (r.proj _).trans (h.boundary s),
    fun z hz => by rw [r.proj]; exact h.proper z hz⟩

end
end WeakSakuma

end

end

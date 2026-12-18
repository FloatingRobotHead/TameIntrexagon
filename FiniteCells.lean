module
public import Statement

/-!
# Sign-face triangulation in finite-dimensional real normed spaces

A label records both weak signs of each affine test. A point on a test
hyperplane has both signs, so subfaces have larger labels. The order
complex of the realized labels triangulates the compact region. Its
vertices have strictly decreasing tangent dimensions along each chain.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

structure AffineTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : E →ₗ[ℝ] ℝ
  c : ℝ

namespace AffineTest
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval (p : AffineTest E) (x : E) : ℝ := p.L x - p.c

theorem eval_cont [FiniteDimensional ℝ E] (p : AffineTest E) : Continuous p.eval :=
  p.L.continuous_of_finiteDimensional.sub continuous_const

theorem eval_mix (p : AffineTest E) (x y : E) {a b : ℝ} (h : a+b = 1) :
    p.eval (a • x + b • y) = a * p.eval x + b * p.eval y := by
  rw [eval,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval,eval]
  rw [show b = 1 - a by linarith]
  ring

end AffineTest

structure FiniteCells (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : Type) [Fintype J] where
  test : J → AffineTest E
  region : Set E
  compact : IsCompact region
  saturated : ∀ x ∈ region, ∀ y : E,
    (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
    (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ region

namespace FiniteCells
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] (A : FiniteCells E J)

def label (x : E) : Set (J × Bool) :=
  {p | if p.2 then 0 ≤ (A.test p.1).eval x else (A.test p.1).eval x ≤ 0}

theorem sub_iff {x y : E} : A.label x ⊆ A.label y ↔
    (∀ i, 0 ≤ (A.test i).eval x → 0 ≤ (A.test i).eval y) ∧
    (∀ i, (A.test i).eval x ≤ 0 → (A.test i).eval y ≤ 0) := by
  constructor
  · exact fun h => ⟨fun i => @h (i,true),fun i => @h (i,false)⟩
  rintro ⟨pos,neg⟩ ⟨i,_|_⟩
  · exact neg i
  exact pos i

abbrev V := ↥(A.label '' A.region)

def center (i : A.V) := i.property.choose

theorem center_mem (i : A.V) : A.center i ∈ A.region := i.property.choose_spec.1
@[simp] theorem center_label (i : A.V) : A.label (A.center i) = i.val := i.property.choose_spec.2

theorem face_mem {i : A.V} {y : E} (h : i.val ⊆ A.label y) : y ∈ A.region := by
  rw [← A.center_label i] at h
  exact A.saturated _ (A.center_mem i) y ((A.sub_iff).mp h).1 ((A.sub_iff).mp h).2

noncomputable instance vertices : Fintype A.V := by
  classical
  exact Fintype.ofFinite _

def Coords (u : A.V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
    ∀ i j, u i ≠ 0 → u j ≠ 0 → i.val ⊆ j.val ∨ j.val ⊆ i.val

def K : Tower.Complex A.V where
  points := {u | A.Coords u}
  nonneg _ h := h.1
  total _ h := h.2.1
  face _ h _ n t f := ⟨n,t,fun i j a b => h.2.2 i j (mt (f i) a) (mt (f j) b)⟩

def point (u : A.V → ℝ) : E := ∑ i, u i • A.center i

/-! ## Uniqueness of barycentric coordinates -/

theorem eval_point {u : A.V → ℝ} (h : A.Coords u) (p : AffineTest E) :
    p.eval (A.point u) = ∑ i, u i * p.eval (A.center i) := by
  simp only [point,AffineTest.eval,map_sum,map_smul,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,h.2.1,one_mul]

theorem first_coord {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  let S := {i : A.V | u i ≠ 0}
  have ne : S.Nonempty := by
    by_contra non
    have z (i) : u i = 0 := by
      by_contra nz
      exact non ⟨i,nz⟩
    have s := h.2.1
    simp [z] at s
  obtain ⟨i,hi,minimal⟩ := Set.Finite.exists_minimalFor (fun i : A.V => i.val) S
    (Set.toFinite S) ne
  exact ⟨i,hi,fun j hj => (h.2.2 i j hi hj).elim id (minimal hj)⟩

theorem point_label {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ A.label (A.point u) = i.val ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  obtain ⟨i,hi,first⟩ := A.first_coord h
  have pos : 0 < u i := lt_of_le_of_ne (h.1 i) hi.symm
  have le (j) (hj : u j ≠ 0) : A.label (A.center i) ⊆ A.label (A.center j) := by
    simpa only [A.center_label] using first j hj
  have up (p) (hp : 0 ≤ (A.test p).eval (A.center i)) (j) :
      0 ≤ u j * (A.test p).eval (A.center j) := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonneg (h.1 j) (((A.sub_iff).mp (le j hj)).1 p hp)
  have down (p) (hp : (A.test p).eval (A.center i) ≤ 0) (j) :
      u j * (A.test p).eval (A.center j) ≤ 0 := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonpos_of_nonneg_of_nonpos (h.1 j) (((A.sub_iff).mp (le j hj)).2 p hp)
  refine ⟨i,hi,?_,first⟩
  rw [← A.center_label i]
  apply Set.Subset.antisymm
  · apply A.sub_iff.mpr
    constructor
    · intro p hp
      by_contra! bad
      rw [A.eval_point h] at hp
      exact (Finset.sum_neg' (s := Finset.univ) (fun j _ => down p bad.le j)
        ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg pos bad⟩).not_ge hp
    intro p hp
    by_contra! bad
    rw [A.eval_point h] at hp
    exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => up p bad.le j)
      ⟨i,Finset.mem_univ _,mul_pos pos bad⟩).not_ge hp
  apply A.sub_iff.mpr
  constructor
  · intro p hp
    rw [A.eval_point h]
    exact Finset.sum_nonneg fun j _ => up p hp j
  intro p hp
  rw [A.eval_point h]
  exact Finset.sum_nonpos fun j _ => down p hp j

theorem point_in_region {u : A.V → ℝ} (h : A.Coords u) : A.point u ∈ A.region := by
  obtain ⟨i,_,m,_⟩ := A.point_label h
  exact A.face_mem (i := i) m.symm.subset

theorem point_continuous : Continuous A.point :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem inj : Set.InjOn A.point A.K.points := by
  let e : ↥A.K.points → E := A.point ∘ Subtype.val
  have dis (z : ↥A.K.points × ↥A.K.points) (hz : z ∈ Position.separated A.K) :
      e z.1 ≠ e z.2 := by
    intro eq
    obtain ⟨i,hi,il,_⟩ := A.point_label (u := z.1.val) z.1.property
    obtain ⟨j,hj,jl,_⟩ := A.point_label (u := z.2.val) z.2.property
    have ij : i = j := Subtype.ext (il.symm.trans ((congrArg A.label eq).trans jl))
    subst j
    exact (hz i).elim hi hj
  intro x hx y hy eq
  by_contra ne
  let u : ↥A.K.points := ⟨x,hx⟩
  let v : ↥A.K.points := ⟨y,hy⟩
  have diff : u ≠ v := fun h => ne (congrArg Subtype.val h)
  let b := fun i => min (u.val i) (v.val i)
  have b0 : ∀ i, 0 ≤ b i := fun i => le_min (A.K.nonneg _ hx i) (A.K.nonneg _ hy i)
  have bu : ∀ i, b i ≤ u.val i := fun _ => min_le_left _ _
  have bv : ∀ i, b i ≤ v.val i := fun _ => min_le_right _ _
  have h : ∑ i, b i < 1 := Position.common_lt diff
  let u' := Position.trim u b b0 bu h
  let v' := Position.trim v b b0 bv h
  have apart : (u',v') ∈ Position.separated A.K := by
    intro i
    rcases le_total (u.val i) (v.val i) with l|l
    · left; simp [u',Position.trim,b,min_eq_left l]
    right; simp [v',Position.trim,b,min_eq_right l]
  have calc_trim (a : ↥A.K.points) (le : ∀ i, b i ≤ a.val i) :
      e (Position.trim a b b0 le h) = (1-∑ i, b i)⁻¹ • (e a - A.point b) := by
    simp only [e,Function.comp_apply,point,Position.trim,div_eq_inv_mul,mul_smul,
      sub_smul,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
  apply dis _ apart
  change e u' = e v'
  unfold u' v'
  rw [calc_trim,calc_trim,show e u = e v from eq]

/-! ## Radial descent to successively larger sign labels -/

/-- Locus of a fixed list of weak signs. -/
theorem closed_constraints (I : Set (J × Bool)) :
    IsClosed {x | I ⊆ A.label x} := by
  have eq : {x | I ⊆ A.label x} = ⋂ i ∈ I, {x | i ∈ A.label x} := by
    ext x
    simp [Set.subset_def]
  rw [eq]
  refine isClosed_iInter (fun i => isClosed_iInter (fun _ => ?_))
  rcases i with ⟨j,_ | _⟩
  · exact isClosed_le (A.test j).eval_cont continuous_const
  exact isClosed_le continuous_const (A.test j).eval_cont

def radialLine (c x : E) (t : ℝ) : E := (1-t) • c + t • x

omit [FiniteDimensional ℝ E] in
theorem radialLine_cont (c x : E) : Continuous (radialLine c x) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- A compact parametric face for the portion of the ray past x. -/
theorem compact_ray {x c : E} (hx : x ∈ A.region) (ne : x ≠ c) :
    IsCompact {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (radialLine c x t)} := by
  let g := fun y : E => ‖y-c‖ / ‖x-c‖
  have cg : Continuous g := ((continuous_id.sub continuous_const).norm).div_const _
  have cl := (A.closed_constraints (A.label x)).preimage (radialLine_cont c x)
  refine (A.compact.image cg).of_isClosed_subset (isClosed_Ici.inter cl) ?_
  rintro t ⟨ht,h⟩
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,?_⟩
  change ‖radialLine c x t - c‖ / ‖x-c‖ = t
  rw [show radialLine c x t - c = t • (x-c) by unfold radialLine; module,
    norm_smul_of_nonneg (zero_le_one.trans ht),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]

/-- If all signs still agree, every strict sign persists locally,
and all zero evaluations vanish identically along the line. -/
theorem signs_near {x c : E} {t : ℝ} (hc : A.label x = A.label c)
    (ht : A.label x = A.label (radialLine c x t)) :
    ∀ᶠ s : ℝ in 𝓝[>] t, A.label x ⊆ A.label (radialLine c x s) := by
  let p (j : J) (s : ℝ) := (A.test j).eval (radialLine c x s)
  have cp (j) : Continuous (p j) := (A.test j).eval_cont.comp (radialLine_cont c x)
  have inc := A.sub_iff.mp hc.subset
  have rev := A.sub_iff.mp ht.symm.subset
  have good : ∀ᶠ s : ℝ in 𝓝[>] t, ∀ j,
      (0 ≤ (A.test j).eval x → 0 ≤ p j s) ∧ ((A.test j).eval x ≤ 0 → p j s ≤ 0) := by
    apply eventually_all.mpr
    intro j
    rcases lt_trichotomy ((A.test j).eval x) 0 with h|h|h
    · have n : p j t < 0 := lt_of_not_ge (fun a => h.not_ge (rev.1 j a))
      have near : ∀ᶠ s in 𝓝[>] t, p j s < 0 :=
        (cp j).continuousWithinAt (isOpen_Iio.mem_nhds n)
      exact near.mono (fun _ hs => ⟨fun a => (h.not_ge a).elim,fun _ => hs.le⟩)
    · have z := (inc.2 j h.le).antisymm (inc.1 j h.ge)
      apply Eventually.of_forall
      intro s
      have zero : p j s = 0 := by
        unfold p radialLine
        rw [AffineTest.eval_mix _ _ _ (by ring),z,h]
        ring
      exact ⟨fun _ => zero.ge,fun _ => zero.le⟩
    have n : 0 < p j t := lt_of_not_ge (fun a => h.not_ge (rev.2 j a))
    have near : ∀ᶠ s in 𝓝[>] t, 0 < p j s :=
      (cp j).continuousWithinAt (isOpen_Ioi.mem_nhds n)
    exact near.mono (fun _ hs => ⟨fun _ => hs.le,fun a => (h.not_ge a).elim⟩)
  exact good.mono (fun _ hs => A.sub_iff.mpr ⟨fun j => (hs j).1,fun j => (hs j).2⟩)

/-- Radial descent in one closed face. -/
theorem larger_label {x c : E} (hx : x ∈ A.region) (ne : x ≠ c)
    (hc : A.label x = A.label c) :
    ∃ y ∈ A.region, A.label x ⊂ A.label y ∧
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (1-a) • c + a • y = x := by
  have one : (1:ℝ) ∈ {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (radialLine c x t)} := by
    simp [radialLine]
  obtain ⟨t,⟨ht,h⟩,largest⟩ := (A.compact_ray hx ne).exists_isMaxOn
    ⟨1,one⟩ continuous_id.continuousOn
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,ssubset_iff_subset_ne.mpr ⟨h,?_⟩,?_⟩
  · intro same
    have near : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    obtain ⟨s,ts,hs⟩ := (near.and (A.signs_near hc same)).exists
    exact ts.not_ge (largest (show s ∈ _ from ⟨ht.trans ts.le,hs⟩))
  have pos := zero_lt_one.trans_le ht
  refine ⟨t⁻¹,inv_pos.mpr pos,inv_le_one_of_one_le₀ ht,?_⟩
  rw [radialLine,smul_add,smul_smul,inv_smul_smul₀ pos.ne',← add_assoc,← add_smul]
  rw [mul_sub,mul_one,inv_mul_cancel₀ pos.ne']
  module

/-- Extend barycentric coordinates by the least label in a chain. -/
theorem join_center (i : A.V) {u : A.V → ℝ} (hu : A.Coords u)
    (sub : ∀ j, u j ≠ 0 → i.val ⊆ j.val)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ v : A.V → ℝ, A.Coords v ∧ A.point v = (1-a) • A.center i + a • A.point u ∧
      ∀ j, v j ≠ 0 → i.val ⊆ j.val := by
  classical
  let v : A.V → ℝ := fun j => (if j = i then 1-a else 0) + a*u j
  have nz (j) (hv : v j ≠ 0) : j = i ∨ u j ≠ 0 := by
    by_cases he : j = i
    · exact Or.inl he
    exact Or.inr (fun h => hv (by simp [v,he,h]))
  have vs (j) (h : v j ≠ 0) : i.val ⊆ j.val := by
    rcases nz _ h with rfl|e
    · exact Subset.rfl
    exact sub _ e
  refine ⟨v,⟨fun j => ?_,?_,?_⟩,?_,vs⟩
  · refine add_nonneg ?_ (mul_nonneg ha (hu.1 j))
    split
    · exact sub_nonneg.mpr ha'
    exact le_rfl
  · simp only [v,Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum,hu.2.1,
      mul_one,sub_add_cancel]
  · intro j k hj hk
    rcases nz _ hj with rfl|h
    · exact .inl (vs _ hk)
    rcases nz _ hk with rfl|e
    · exact .inr (vs _ hj)
    exact hu.2.2 j k h e
  simp only [point,v,add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Finset.smul_sum]

/-- Every point of the arrangement has coordinates supported on a
chain of labels, each of which contains the point's own sign label. -/
theorem surj (x : E) (hx : x ∈ A.region) :
    ∃ u : A.V → ℝ, A.Coords u ∧ A.point u = x ∧ ∀ j, u j ≠ 0 → A.label x ⊆ j.val := by
  classical
  generalize eq : (A.label x)ᶜ.ncard = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    let i : A.V := ⟨A.label x,x,hx,rfl⟩
    by_cases e : x = A.center i
    · let u : A.V → ℝ := fun j => if j = i then 1 else 0
      have nz (j) (h : u j ≠ 0) : j = i :=
        by_contra (fun he => h (if_neg he))
      refine ⟨u,⟨fun j => ?_,?_,?_⟩,?_,?_⟩
      · unfold u
        split <;> norm_num
      · simp [u]
      · intro j k hj hk
        rw [nz j hj,nz k hk]
        exact Or.inl Subset.rfl
      · simpa only [point,u,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq'] using e.symm
      intro j hj
      rw [nz j hj]
    have hc : A.label x = A.label (A.center i) := (A.center_label i).symm
    obtain ⟨y,hy,hlt,a,ha,ha',mix⟩ := A.larger_label hx e hc
    have smaller : (A.label y)ᶜ ⊂ (A.label x)ᶜ := by
      apply ssubset_iff_subset_ne.mpr
      exact ⟨compl_subset_compl.mpr hlt.1,fun h => hlt.2 (compl_injective h).subset⟩
    obtain ⟨u,hu,p,s⟩ := ih _ ((ncard_lt_ncard smaller).trans_eq eq) y hy rfl
    obtain ⟨v,hv,g,t⟩ := A.join_center i hu
      (fun j h => hlt.1.trans (s j h)) ha.le ha'
    rw [p,mix] at g
    exact ⟨v,hv,g,t⟩

/-! ## Face dimensions -/

/-- Directions parallel to all the planes containing the face. -/
def tangent (i : A.V) : Submodule ℝ E :=
  ⨅ k : {k : J // (A.test k).eval (A.center i) = 0}, (A.test k.val).L.ker

theorem mem_tangent {i : A.V} {x : E} :
    x ∈ A.tangent i ↔ ∀ k, (A.test k).eval (A.center i) = 0 → (A.test k).L x = 0 := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

theorem active_mono {i j : A.V} (h : i.val ⊆ j.val) (k : J)
    (e : (A.test k).eval (A.center i) = 0) : (A.test k).eval (A.center j) = 0 := by
  rw [← A.center_label i,← A.center_label j] at h
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  exact (neg k e.le).antisymm (pos k e.ge)

theorem tangent_le {i j : A.V} (h : i.val ⊆ j.val) : A.tangent j ≤ A.tangent i := by
  intro v hv
  exact A.mem_tangent.mpr fun k e => A.mem_tangent.mp hv k (A.active_mono h k e)

theorem center_sub_mem {i j : A.V} (h : i.val ⊆ j.val) :
    A.center i - A.center j ∈ A.tangent i := by
  apply A.mem_tangent.mpr
  intro k e
  rw [map_sub,sub_eq_zero]
  exact (sub_eq_zero.mp e).trans (sub_eq_zero.mp (A.active_mono h k e)).symm

/-- A strict inclusion of sign labels gains an active plane. -/
theorem new_active {i j : A.V} (h : i.val ⊂ j.val) :
    ∃ k, (A.test k).eval (A.center j) = 0 ∧ (A.test k).eval (A.center i) ≠ 0 := by
  have sub := h.1
  rw [← A.center_label i,← A.center_label j] at sub
  obtain ⟨pos,neg⟩ := A.sub_iff.mp sub
  by_contra! no
  apply h.2
  rw [← A.center_label i,← A.center_label j]
  apply A.sub_iff.mpr
  constructor
  · intro k hk
    by_contra! lt
    exact lt.ne (no k ((neg k lt.le).antisymm hk))
  intro k hk
  by_contra! lt
  exact lt.ne' (no k (hk.antisymm (pos k lt.le)))

theorem tangent_lt {i j : A.V} (h : i.val ⊂ j.val) : A.tangent j < A.tangent i := by
  refine lt_of_le_not_ge (A.tangent_le h.1) fun bad => ?_
  obtain ⟨k,ej,ei⟩ := A.new_active h
  have e := A.mem_tangent.mp (bad (A.center_sub_mem h.1)) k ej
  rw [map_sub,sub_eq_zero] at e
  exact ei (sub_eq_zero.mpr (e.trans (sub_eq_zero.mp ej)))

def rank (i : A.V) := Module.finrank ℝ (A.tangent i)

theorem rank_drop {i j : A.V} (h : i.val ⊂ j.val) : A.rank j < A.rank i :=
  Submodule.finrank_lt_finrank_of_lt (A.tangent_lt h)

theorem rank_inj {i j : A.V} (h : i.val ⊆ j.val ∨ j.val ⊆ i.val)
    (e : A.rank i = A.rank j) : i = j := by
  by_contra ne
  have nv : i.val ≠ j.val := fun v => ne (Subtype.ext v)
  rcases h with l|r
  · exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨l,nv⟩)).ne e.symm
  exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨r,nv.symm⟩)).ne e

/-! ## Realization as an embedded complex -/

def realize : ↥A.K.points → E := A.point ∘ Subtype.val

theorem realize_embedding : IsEmbedding A.realize := by
  letI : CompactSpace ↥A.K.points := isCompact_iff_compactSpace.mp A.K.compact
  have c : Continuous A.realize := A.point_continuous.comp continuous_subtype_val
  exact (c.isClosedEmbedding (fun x y h => Subtype.ext (A.inj x.property y.property h))).isEmbedding

theorem realize_range : range A.realize = A.region := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact A.point_in_region x.property
  intro y hy
  obtain ⟨p,hp,eq,_⟩ := A.surj y hy
  exact ⟨⟨p,hp⟩,eq⟩

end FiniteCells
end
end WeakSakuma
end

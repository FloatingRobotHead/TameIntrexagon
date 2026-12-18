module

public import Tame.SmallFibers
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Avoiding countably many compact sets by a small change of weight

At a nonzero level, at least one of two different weights avoids the
level at each point. A finite clopen refinement makes the choice continuous
on the compact set in question. Urysohn's lemma then interpolates the two
choices on the ambient space without increasing the maximum correction.
-/

namespace Tame
open Set
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {ι : Type*} [Countable ι] (g : B → ℝ) (hg : Continuous g) {L : ℝ}

include hg in
theorem open_avoid_level {S : Set B} (hc : IsCompact S) :
    IsOpen {f : C(B, ℝ) | ∀ x ∈ S, g x * f x ≠ L} := by
  let F := {z : C(B, ℝ) × B | z.2 ∈ S ∧ g z.2 * z.1 z.2 = L}
  have ev : Continuous (fun z : C(B, ℝ) × B => z.1 z.2) := continuous_eval
  have closed : IsClosed F := (hc.isClosed.preimage continuous_snd).inter
    (isClosed_eq ((hg.comp continuous_snd).mul ev) continuous_const)
  have eq : {f : C(B, ℝ) | ∀ x ∈ S, g x * f x ≠ L} = (Prod.fst '' F)ᶜ := by
    ext f
    constructor
    · rintro h ⟨⟨k,x⟩,⟨hx,he⟩,hk⟩
      change k = f at hk
      subst k
      exact h x hx he
    · intro h x hx he
      exact h ⟨(f,x),⟨hx,he⟩,rfl⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace F closed).isOpen_compl

include hg in
theorem dense_avoid_level (hL : 0 < L) {S : Set B} (hc : IsCompact S)
    (hd : IsTotallyDisconnected S) :
    Dense {f : C(B, ℝ) | ∀ x ∈ S, g x * f x ≠ L} := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  letI : TotallyDisconnectedSpace S := totallyDisconnectedSpace_subtype_iff.mpr hd
  apply Metric.dense_iff.mpr
  intro f r hr
  let a : Bool → ℝ := fun i => if i then r/2 else 0
  let U : Bool → Set S := fun i => {x | g x * (f x + a i) ≠ L}
  have op (i : Bool) : IsOpen (U i) := by
    have c : Continuous (fun x : S => g x * (f x + a i)) :=
      (hg.comp continuous_subtype_val).mul
        ((f.continuous.comp continuous_subtype_val).add continuous_const)
    exact (isClosed_eq c (continuous_const : Continuous (fun _ : S => L))).isOpen_compl
  have cover (x : S) : ∃ i, connectedComponent x ⊆ U i := by
    rw [connectedComponent_eq_singleton]
    simp only [singleton_subset_iff]
    by_cases h : g x * f x = L
    · refine ⟨true,?_⟩
      change g x * (f x + r / 2) ≠ L
      have hn : g x ≠ 0 := fun e => hL.ne (by rwa [e,zero_mul] at h)
      rw [mul_add,h]
      intro eq
      exact mul_ne_zero hn (half_pos hr).ne' (by linarith)
    · exact ⟨false,by simpa [U,a] using h⟩
  obtain ⟨tag,_,cl,hit⟩ := Continuation.clopen_refinement op cover
  let P : Bool → Set B := fun i => Subtype.val '' {x : S | tag x = i}
  have closed (i : Bool) : IsClosed (P i) :=
    ((cl i).isClosed.isCompact.image continuous_subtype_val).isClosed
  have dis : Disjoint (P false) (P true) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have hxy : y = x := Subtype.ext e
    subst y
    exact Bool.false_ne_true ((show tag x = false from hx).symm.trans hy)
  obtain ⟨w,hw0,hw1,bound⟩ :=
    exists_continuous_zero_one_of_isClosed (closed false) (closed true) dis
  let f' : C(B,ℝ) := ⟨fun x => f x + r/2 * w x,
    f.continuous.add (continuous_const.mul w.continuous)⟩
  refine ⟨f',?_,?_⟩
  · apply (ContinuousMap.dist_lt_iff (f := f') (g := f) hr).mpr
    intro x
    change dist (f x + r/2*w x) (f x) < r
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (mul_nonneg (half_pos hr).le (bound x).1)]
    exact (mul_le_of_le_one_right (half_pos hr).le (bound x).2).trans_lt (half_lt_self hr)
  · intro x hx
    let y : S := ⟨x,hx⟩
    have hy := hit y
    change g x * (f x + a (tag y)) ≠ L at hy
    change g x * (f x + r/2 * w x) ≠ L
    cases h : tag y with
    | false =>
      have hw : w x = 0 := hw0 (show x ∈ P false from ⟨y,h,rfl⟩)
      simpa only [h,a,hw,mul_zero,Bool.false_eq_true,if_false] using hy
    | true =>
      have hw : w x = 1 := hw1 (show x ∈ P true from ⟨y,h,rfl⟩)
      simpa only [h,a,hw,mul_one,if_true] using hy

include hg in
theorem avoid_levels (hL : 0 < L) (S : ι → Set B)
    (hc : ∀ i, IsCompact (S i)) (hd : ∀ i, IsTotallyDisconnected (S i)) :
    ∃ f : C(B, ℝ), (∀ x, f x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ i x, x ∈ S i → g x * f x ≠ L := by
  let U := fun i => {f : C(B, ℝ) | ∀ x ∈ S i, g x * f x ≠ L}
  have dense : Dense (⋂ i, U i) :=
    dense_iInter_of_isOpen (f := U) (fun i => open_avoid_level g hg (L := L) (hc i))
      (fun i => dense_avoid_level g hg hL (hc i) (hd i))
  obtain ⟨f,near,avoids⟩ := Metric.dense_iff.mp dense (ContinuousMap.const B 1)
    (1/4) (by norm_num)
  refine ⟨f,fun x => ?_,mem_iInter.mp avoids⟩
  have h : dist (f x) (1:ℝ) < 1/4 :=
    (ContinuousMap.dist_lt_iff (f := f) (g := ContinuousMap.const B 1)
      (by norm_num : (0:ℝ) < 1/4)).mp near x
  rw [Real.dist_eq,abs_lt] at h
  constructor <;> linarith

end
end Tame

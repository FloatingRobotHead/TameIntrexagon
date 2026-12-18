module

public import Tame.SmallFibers
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Rat.Encodable

@[expose] public section
namespace Tame
open Set Topology

/-!
# Removing countably many thin slices of a compact family

A compact planar set of empty interior meets every line of a suitably
chosen countable dense rectangular grid in a totally disconnected set.
If all joint fibers are totally disconnected, the preimages of these
sections are themselves compact totally disconnected sets. Off those
sections, any connected subset has both coordinates constant.
-/

theorem vertical_grid (Q : Set (ℝ × ℝ)) (hc : IsCompact Q) (empty : interior Q = ∅) :
    ∃ D : Set ℝ, D.Countable ∧ Dense D ∧
      ∀ d ∈ D, IsTotallyDisconnected {y : ℝ | (d,y) ∈ Q} := by
  let J := {p : ℚ × ℚ // p.1 < p.2}
  let I (p : J) := Ioo (p.val.1 : ℝ) (p.val.2 : ℝ)
  let U (p : J) := ⋃ y ∈ I p, {x : ℝ | (x,y) ∉ Q}
  have op (p : J) : IsOpen (U p) :=
    isOpen_biUnion fun y _ => hc.isClosed.isOpen_compl.preimage
      ((continuous_id : Continuous (fun x : ℝ => x)).prodMk (continuous_const (y := y)))
  have dq : Dense Qᶜ := by rw [dense_iff_closure_eq, closure_compl, empty, compl_empty]
  have de (p : J) : Dense (U p) := by
    apply dense_iff_inter_open.mpr
    intro W ow nw
    have ni : (I p).Nonempty := nonempty_Ioo.mpr (Rat.cast_lt.mpr p.property)
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,miss⟩ :=
      dq.inter_open_nonempty (W ×ˢ I p) (ow.prod isOpen_Ioo) (nw.prod ni)
    exact ⟨x,hx,mem_biUnion hy miss⟩
  obtain ⟨D,sub,count,dense⟩ := (dense_iInter_of_isOpen op de).exists_countable_dense_subset
  refine ⟨D,count,dense,?_⟩
  intro d hd
  apply isTotallyDisconnected_iff_lt.mpr
  intro x _ y _ xy
  obtain ⟨p,xp,py⟩ := exists_rat_btwn xy
  obtain ⟨q,pq,qy⟩ := exists_rat_btwn py
  let j : J := ⟨(p,q), Rat.cast_lt.mp pq⟩
  obtain ⟨z,hz,miss⟩ := mem_iUnion₂.mp (mem_iInter.mp (sub hd) j)
  exact ⟨z,miss,xp.trans hz.1,hz.2.trans qy⟩

theorem rectangular_grid (Q : Set (ℝ × ℝ)) (hc : IsCompact Q) (empty : interior Q = ∅) :
    ∃ D E : Set ℝ, D.Countable ∧ E.Countable ∧ Dense D ∧ Dense E ∧
      (∀ d ∈ D, IsTotallyDisconnected {y : ℝ | (d,y) ∈ Q}) ∧
      (∀ e ∈ E, IsTotallyDisconnected {x : ℝ | (x,e) ∈ Q}) := by
  let h := Homeomorph.prodComm ℝ ℝ
  obtain ⟨D,cd,dd,sd⟩ := vertical_grid Q hc empty
  obtain ⟨E,ce,de,se⟩ := vertical_grid (h ⁻¹' Q) (h.isCompact_preimage.mpr hc)
    (by rw [← h.preimage_interior,empty,preimage_empty])
  exact ⟨D,E,cd,ce,dd,de,sd,se⟩

variable {B : Type*} [TopologicalSpace B]

private theorem thin_slice (S : Set B) (a b : B → ℝ) (hc : IsCompact S)
    (ca : Continuous a) (cb : Continuous b)
    (fib : ∀ u v, IsTotallyDisconnected {x ∈ S | a x = u ∧ b x = v})
    (d : ℝ) (hs : IsTotallyDisconnected {y | (d,y) ∈ (fun x => (a x,b x)) '' S}) :
    IsCompact {x ∈ S | a x = d} ∧ IsTotallyDisconnected {x ∈ S | a x = d} := by
  refine ⟨hc.inter_right (isClosed_eq ca continuous_const),?_⟩
  apply Continuation.isTotallyDisconnected_of_image_fibers cb.continuousOn
  · intro T sub
    apply hs T
    intro y hy
    obtain ⟨x,⟨hx,eq⟩,rfl⟩ := sub hy
    exact ⟨x,hx,Prod.ext eq rfl⟩
  · intro y _ T sub
    apply fib d y T
    intro x hx
    exact ⟨(sub hx).1.1,(sub hx).1.2,(sub hx).2⟩

omit [TopologicalSpace B] in
private theorem image_avoids_grid {T : Set B} {D : Set ℝ} (dense : Dense D)
    (a : B → ℝ) (miss : ∀ x ∈ T, a x ∉ D) : IsTotallyDisconnected (a '' T) := by
  apply isTotallyDisconnected_iff_lt.mpr
  intro x _ y _ xy
  obtain ⟨d,hd,btw⟩ := dense.exists_between xy
  refine ⟨d,?_,btw⟩
  rintro ⟨z,hz,rfl⟩
  exact miss z hz hd

theorem slicing (S : Set B) (a b : B → ℝ) (hc : IsCompact S)
    (ca : Continuous a) (cb : Continuous b)
    (empty : interior ((fun x => (a x,b x)) '' S) = ∅)
    (fib : ∀ u v, IsTotallyDisconnected {x ∈ S | a x = u ∧ b x = v}) :
    ∃ F : ℕ → Set B, (∀ i, IsCompact (F i) ∧ IsTotallyDisconnected (F i)) ∧
      ∀ T ⊆ S, (∀ i x, x ∈ T → x ∉ F i) → IsTotallyDisconnected T := by
  obtain ⟨D,E,cd,ce,dd,de,sd,se⟩ := rectangular_grid _ (hc.image (ca.prodMk cb)) empty
  letI : Countable D := cd.to_subtype
  letI : Countable E := ce.to_subtype
  letI : Nonempty D := dd.nonempty.to_subtype
  obtain ⟨idx,onto⟩ := exists_surjective_nat (D ⊕ E)
  let G : D ⊕ E → Set B := Sum.elim (fun d => {x ∈ S | a x = d.val})
    (fun e => {x ∈ S | b x = e.val})
  have good (j) : IsCompact (G j) ∧ IsTotallyDisconnected (G j) := by
    cases j with
    | inl d => exact thin_slice S a b hc ca cb fib d.val (sd d.val d.property)
    | inr e =>
      apply thin_slice S b a hc cb ca
      · intro u v T sub
        apply fib v u T
        intro x hx
        exact ⟨(sub hx).1,(sub hx).2.2,(sub hx).2.1⟩
      · intro T sub
        apply se e.val e.property T
        intro y hy
        obtain ⟨x,hx,eq⟩ := sub hy
        exact ⟨x,hx,congrArg Prod.swap eq⟩
  refine ⟨G ∘ idx,fun i => good (idx i),?_⟩
  intro T sub miss
  have ma : IsTotallyDisconnected (a '' T) := by
    apply image_avoids_grid dd
    intro x hx hd
    obtain ⟨i,hi⟩ := onto (.inl ⟨a x,hd⟩)
    apply miss i x hx
    rw [Function.comp_apply,hi]
    exact ⟨sub hx,rfl⟩
  have mb : IsTotallyDisconnected (b '' T) := by
    apply image_avoids_grid de
    intro x hx he
    obtain ⟨i,hi⟩ := onto (.inr ⟨b x,he⟩)
    apply miss i x hx
    rw [Function.comp_apply,hi]
    exact ⟨sub hx,rfl⟩
  intro V vs con x hx y hy
  have va := ma (a '' V) (image_mono vs) (con.image a ca.continuousOn)
  have vb := mb (b '' V) (image_mono vs) (con.image b cb.continuousOn)
  apply fib (a x) (b x) V _ con hx hy
  intro z hz
  exact ⟨sub (vs hz),va (mem_image_of_mem a hz) (mem_image_of_mem a hx),
    vb (mem_image_of_mem b hz) (mem_image_of_mem b hx)⟩

end Tame

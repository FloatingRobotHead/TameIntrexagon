module

public import GridSlices
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace Tame
open Set Topology

/-!
# Choosing slices away from a countable family of closed exceptional sets

A compact planar set of empty interior meets every line of a suitably
chosen countable dense rectangular grid in a totally disconnected set.
If all joint fibers are totally disconnected, the preimages of these
sections are themselves compact totally disconnected sets. Off those
sections, any connected subset has both coordinates constant.
-/

variable {ι : Type*} [Countable ι]

theorem vertical_grid_avoiding (Q : Set (ℝ × ℝ)) (hc : IsCompact Q) (empty : interior Q = ∅)
    (A : ι → Set ℝ) (closed : ∀ j, IsClosed (A j)) (thin : ∀ j, interior (A j) = ∅) :
    ∃ D : Set ℝ, D.Countable ∧ Dense D ∧ (∀ d ∈ D, ∀ j, d ∉ A j) ∧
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
  let V : J ⊕ ι → Set ℝ := Sum.elim U (fun j => (A j)ᶜ)
  have ov (j) : IsOpen (V j) := by
    cases j with
    | inl i => exact op i
    | inr i => exact (closed i).isOpen_compl
  have dv (j) : Dense (V j) := by
    cases j with
    | inl i => exact de i
    | inr i =>
      change Dense (A i)ᶜ
      rw [dense_iff_closure_eq, closure_compl, thin, compl_empty]
  obtain ⟨D,sub,count,dense⟩ := (dense_iInter_of_isOpen ov dv).exists_countable_dense_subset
  refine ⟨D,count,dense,fun _ hd j => mem_iInter.mp (sub hd) (.inr j),?_⟩
  intro d hd
  apply isTotallyDisconnected_iff_lt.mpr
  intro x _ y _ xy
  obtain ⟨p,xp,py⟩ := exists_rat_btwn xy
  obtain ⟨q,pq,qy⟩ := exists_rat_btwn py
  let j : J := ⟨(p,q), Rat.cast_lt.mp pq⟩
  obtain ⟨z,hz,miss⟩ := mem_iUnion₂.mp (show d ∈ U j from mem_iInter.mp (sub hd) (.inl j))
  exact ⟨z,miss,xp.trans hz.1,hz.2.trans qy⟩

theorem rectangular_grid_avoiding (Q : Set (ℝ × ℝ)) (hc : IsCompact Q) (empty : interior Q = ∅)
    (A : ι → Set ℝ) (closed : ∀ j, IsClosed (A j)) (thin : ∀ j, interior (A j) = ∅) :
    ∃ D E : Set ℝ, D.Countable ∧ E.Countable ∧ Dense D ∧ Dense E ∧
      (∀ d ∈ D, ∀ j, d ∉ A j) ∧ (∀ e ∈ E, ∀ j, e ∉ A j) ∧
      (∀ d ∈ D, IsTotallyDisconnected {y : ℝ | (d,y) ∈ Q}) ∧
      (∀ e ∈ E, IsTotallyDisconnected {x : ℝ | (x,e) ∈ Q}) := by
  let h := Homeomorph.prodComm ℝ ℝ
  obtain ⟨D,cd,dd,ad,sd⟩ := vertical_grid_avoiding Q hc empty A closed thin
  obtain ⟨E,ce,de,ae,se⟩ := vertical_grid_avoiding (h ⁻¹' Q) (h.isCompact_preimage.mpr hc)
    (by rw [← h.preimage_interior,empty,preimage_empty]) A closed thin
  exact ⟨D,E,cd,ce,dd,de,ad,ae,sd,se⟩

variable {B : Type*} [TopologicalSpace B]

omit [Countable ι] in
private theorem good_thin_slice (S : Set B) (a b : B → ℝ) (hc : IsCompact S)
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

omit [Countable ι] [TopologicalSpace B] in
private theorem image_misses_grid {T : Set B} {D : Set ℝ} (dense : Dense D)
    (a : B → ℝ) (miss : ∀ x ∈ T, a x ∉ D) : IsTotallyDisconnected (a '' T) := by
  apply isTotallyDisconnected_iff_lt.mpr
  intro x _ y _ xy
  obtain ⟨d,hd,btw⟩ := dense.exists_between xy
  refine ⟨d,?_,btw⟩
  rintro ⟨z,hz,rfl⟩
  exact miss z hz hd

theorem slicing_avoiding (S : Set B) (a b : B → ℝ) (hc : IsCompact S)
    (ca : Continuous a) (cb : Continuous b)
    (empty : interior ((fun x => (a x,b x)) '' S) = ∅)
    (fib : ∀ u v, IsTotallyDisconnected {x ∈ S | a x = u ∧ b x = v})
    (A : ι → Set ℝ) (closed : ∀ j, IsClosed (A j)) (thin : ∀ j, interior (A j) = ∅) :
    ∃ F : ℕ → Set B, (∀ i, IsCompact (F i) ∧ IsTotallyDisconnected (F i) ∧ F i ⊆ S ∧
      (∀ x ∈ F i, (∀ j, a x ∉ A j) ∨ (∀ j, b x ∉ A j))) ∧
      ∀ T ⊆ S, (∀ i x, x ∈ T → x ∉ F i) → IsTotallyDisconnected T := by
  obtain ⟨D,E,cd,ce,dd,de,ad,ae,sd,se⟩ := rectangular_grid_avoiding _
    (hc.image (ca.prodMk cb)) empty A closed thin
  letI : Countable D := cd.to_subtype
  letI : Countable E := ce.to_subtype
  letI : Nonempty D := dd.nonempty.to_subtype
  obtain ⟨idx,onto⟩ := exists_surjective_nat (D ⊕ E)
  let G : D ⊕ E → Set B := Sum.elim (fun d => {x ∈ S | a x = d.val})
    (fun e => {x ∈ S | b x = e.val})
  have good (j) : IsCompact (G j) ∧ IsTotallyDisconnected (G j) := by
    cases j with
    | inl d => exact good_thin_slice S a b hc ca cb fib d.val (sd d.val d.property)
    | inr e =>
      apply good_thin_slice S b a hc cb ca
      · intro u v T sub
        apply fib v u T
        intro x hx
        exact ⟨(sub hx).1,(sub hx).2.2,(sub hx).2.1⟩
      · intro T sub
        apply se e.val e.property T
        intro y hy
        obtain ⟨x,hx,eq⟩ := sub hy
        exact ⟨x,hx,congrArg Prod.swap eq⟩
  have bound (j) : G j ⊆ S ∧ ∀ x ∈ G j, (∀ u, a x ∉ A u) ∨ (∀ u, b x ∉ A u) := by
    cases j with
    | inl d =>
      refine ⟨fun _ h => h.1,fun x hx => Or.inl ?_⟩
      rw [show a x = d.val from hx.2]
      exact ad d.val d.property
    | inr e =>
      refine ⟨fun _ h => h.1,fun x hx => Or.inr ?_⟩
      rw [show b x = e.val from hx.2]
      exact ae e.val e.property
  refine ⟨G ∘ idx,fun i => ⟨(good (idx i)).1,(good (idx i)).2,bound (idx i)⟩,?_⟩
  intro T sub miss
  have ma : IsTotallyDisconnected (a '' T) := by
    apply image_misses_grid dd
    intro x hx hd
    obtain ⟨i,hi⟩ := onto (.inl ⟨a x,hd⟩)
    apply miss i x hx
    rw [Function.comp_apply,hi]
    exact ⟨sub hx,rfl⟩
  have mb : IsTotallyDisconnected (b '' T) := by
    apply image_misses_grid de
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

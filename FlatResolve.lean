module

public import StripRange
public import CappedCircles
public import FlatTools

/-!
# Finite plane control under simultaneous surgery

For each paired double circle require finite plane covers only for the two
joining strips in its chart. The chart may be reparametrized and the source
pieces need not themselves be triangulated. The assembled disk inherits a
finite plane cover in the projection.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Crossing
noncomputable section

variable {X : Type} [TopologicalSpace X] {f : StandardDisk → X}
    {U : Set X} {q : X → R3}

def FlatCrossings (C : CappedCircles f U) (q : X → R3) : Prop :=
  ∀ i j, i ≠ j → range (f ∘ C.γ i) = range (f ∘ C.γ j) →
    ∀ W : Set X, IsOpen W → range (f ∘ C.γ i) ⊆ W →
    ∃ g : LocalCrossing f U (C.γ i) (C.γ j), range g.chart ⊆ W ∧
      ∀ b : Bool, FlatCover (range (fun p : T × I => q (g.box b (p.1,lo p.2,hi p.2)))) 2

variable [T2Space X] {p : ConnectedCover X} {d : StandardDisk → p.E} {C : T → X}

theorem CappedCircles.flat_bands (H : CappedCircles (p.q ∘ d) U) (fc : FlatCrossings H q)
    (two : p.Two) (hd : IsEmbedding d) :
    ∃ G : BandProjection (p.q ∘ d) U, ∀ i,
      FlatCover (range (fun z : T × I => q (G.chart i (z.1,lo z.2,hi z.2)))) 2 := by
  classical
  let R : TransverseCircles (p.q ∘ d) U :=
    ⟨H.L,H.γ,H.emb,H.sep,H.locus,fun i _ _ h e => (h ((H.projected i).injective e)).elim,by
      intro i j ne _ _ same W op sub
      obtain ⟨g,b,_⟩ := fc i j ne same W op sub
      exact ⟨g,b⟩⟩
  have sign := negative_double_circles two hd H.emb H.sep H.locus R.sign
  obtain ⟨m,inv,paired⟩ := separate_double_circles two hd H.emb H.sep H.locus sign
  let e := Fintype.equivFin H.L
  let K := {i : H.L // e i < e (m i)}
  let S (i : K) := range (p.q ∘ d ∘ H.γ i.val)
  have co (i : K) : IsCompact (S i) := isCompact_range (paired _).2.1.continuous
  have ap (i j : K) (ne : i ≠ j) : Disjoint (S i) (S j) := by
    have g : m i.val ≠ j.val := by
      intro h
      have n := j.property
      rw [← h,inv] at n
      exact i.property.not_ge n.le
    exact R.curve_disjoint (AtMostTwo.proj two hd.injective) (paired i.val).1.symm
      (fun h => ne (Subtype.ext h)) g (paired _).2.2
  obtain ⟨W,op,sub,dis⟩ := finite_disjoint_neighborhoods S co ap
  choose g bound flat using (fun i : K => fc i.val (m i.val)
    (paired _).1.symm (paired _).2.2 (W i) (op i) (sub i))
  have loc (z) : (∃ w, z ≠ w ∧ (p.q ∘ d) z = (p.q ∘ d) w) ↔
      ∃ i : K, z ∈ range (H.γ i.val) ∪ range (H.γ (m i.val)) := by
    rw [H.locus]
    constructor
    · rintro ⟨i,s,h⟩
      rcases lt_or_gt_of_ne (e.injective.ne (paired i).1.symm) with l|l
      · exact ⟨⟨i,l⟩,.inl ⟨s,h⟩⟩
      exact ⟨⟨m i,by rwa [inv]⟩,.inr ⟨s,by simpa only [inv i] using h⟩⟩
    rintro ⟨i,a|b⟩
    · exact ⟨i.val,a⟩
    exact ⟨m i.val,b⟩
  refine ⟨LocalCrossing.assemble (a := fun i : K => H.γ i.val)
    (b := fun i => H.γ (m i.val)) g (fun i => H.sep _ _ (paired _).1.symm)
    (fun i j ne => (dis i j ne).mono (bound i) (bound j)) loc,?_⟩
  exact fun i => flat i.1 i.2

theorem CappedCircles.flat_resolve (H : CappedCircles (p.q ∘ d) U) (fc : FlatCrossings H q)
    (two : p.Two) (hd : IsEmbedding d) (bd : ∀ s, p.q (d (diskBoundary s)) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U)
    (old : FlatCover (range (q ∘ p.q ∘ d)) 2) :
    ∃ e : StandardDisk → X, IsClosedEmbedding e ∧
      (∀ s, e (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U) ∧ FlatCover (range (q ∘ e)) 2 := by
  obtain ⟨G,h⟩ := H.flat_bands fc two hd
  let A (i : G.L) := range (fun z : T × I => q (G.chart i (z.1,lo z.2,hi z.2)))
  let S := range (q ∘ p.q ∘ d) ∪ ⋃ i, A i
  have cover : FlatCover S 2 := old.union (flatCover_iUnion h)
  have keep : range (p.q ∘ d) ⊆ q ⁻¹' S := by
    rintro _ ⟨z,rfl⟩
    exact .inl ⟨z,rfl⟩
  have strips (i : G.L) (s : T) (t : I) : G.chart i (s,lo t,hi t) ∈ q ⁻¹' S :=
    .inr (mem_iUnion.mpr ⟨i,(s,t),rfl⟩)
  obtain ⟨e,em,b,o,sub⟩ := G.resolve_in (p.cov.continuous.comp hd.continuous)
    (AtMostTwo.proj two hd.injective) bd prop keep strips
  refine ⟨e,em,b,o,cover.mono ?_⟩
  rintro _ ⟨z,rfl⟩
  exact sub (mem_range_self z)

end
end WeakSakuma
end

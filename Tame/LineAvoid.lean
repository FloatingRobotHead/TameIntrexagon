module

public import Tame.BoxGaps
public import Tame.AvoidLevels

@[expose] public section

/-!
# Avoiding a countable list of lines, including lines with straight arcs

Use the original knot only as a continuous encoding of a real number
modulo one. At a fixed line the image of its contact times under the
distance coordinate q has no intervals. The second-gap multiplier can
therefore depend on the pair (K(q(W)), q(Z) - q(W)).
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w L : ℝ}

def collapsed (l : LineParam) : Set ℝ :=
  lineCoordinate K.curve (through K l) '' (Icc (0:ℝ) 3 ∩ K.curve ⁻¹' through K l)

theorem collapsed_small (l : LineParam) :
    IsCompact (collapsed K l) ∧ IsTotallyDisconnected (collapsed K l) := by
  have c : Continuous (fun t : ℝ => lineCoordinate K.curve (through K l) t) := by
    have cm : Continuous (fun t : ℝ => (l, t)) := continuous_const.prodMk continuous_id
    have H := (line_normalization K).2.comp cm
    exact H
  refine ⟨(isCompact_Icc.inter_right
    ((axisLine_closed (K.curve l.1) l.2).preimage K.continuous)).image c, ?_⟩
  obtain ⟨_,_,mono,eq⟩ := lineCoordinate_properties K.continuous
    (axisLine_closed (K.curve l.1) l.2) (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  rw [isTotallyDisconnected_iff_lt]
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ lt
  have ab := mono.reflect_lt lt
  have miss := mt (eq a b ab).mpr lt.ne
  push Not at miss
  obtain ⟨t,⟨at',tb⟩,out⟩ := miss
  have at₀ : a < t := at'.lt_of_ne (by rintro rfl; exact out ha.2)
  have tb₀ : t < b := tb.lt_of_ne (by rintro rfl; exact out hb.2)
  have unique (x) (hx : K.curve x ∈ through K l)
      (e : lineCoordinate K.curve (through K l) x = lineCoordinate K.curve (through K l) t) :
      False := by
    rcases lt_trichotomy x t with h|rfl|h
    · exact out ((eq x t h).mp e t ⟨h.le,le_rfl⟩)
    · exact out hx
    · exact out ((eq t x h).mp e.symm t ⟨le_rfl,h.le⟩)
  refine ⟨lineCoordinate K.curve (through K l) t, ?_,
    (mono at₀.le).lt_of_ne (unique a ha.2), (mono tb₀.le).lt_of_ne (Ne.symm (unique b hb.2))⟩
  rintro ⟨x,hx,e⟩
  exact unique x hx.2 e

def piece (l : LineParam) (n : ℤ) : Set (Space × ℝ) :=
  (fun x : ℝ × ℝ => (K.curve x.1,x.2-x.1)) ''
    ((collapsed K l ∩ Icc ((n:ℝ)/2) ((n:ℝ)/2+1/2)) ×ˢ collapsed K l)

theorem piece_small (l : LineParam) (n : ℤ) :
    IsCompact (piece K l n) ∧ IsTotallyDisconnected (piece K l n) := by
  obtain ⟨hc,hd⟩ := collapsed_small K l
  let D := (collapsed K l ∩ Icc ((n:ℝ)/2) ((n:ℝ)/2+1/2)) ×ˢ collapsed K l
  have cD : IsCompact D := (hc.inter_right isClosed_Icc).prod hc
  letI : CompactSpace D := isCompact_iff_compactSpace.mp cD
  let f : D → Space × ℝ := fun x => (K.curve x.val.1,x.val.2-x.val.1)
  have cf : Continuous f := (K.continuous.comp continuous_subtype_val.fst).prodMk
    (continuous_subtype_val.snd.sub continuous_subtype_val.fst)
  have inj : Function.Injective f := by
    intro x y same
    obtain ⟨a,b⟩ := Prod.mk.inj same
    obtain ⟨xl,xr⟩ := x.property.1.2
    obtain ⟨yl,yr⟩ := y.property.1.2
    have first : x.val.1 = y.val.1 := by
      rcases lt_trichotomy x.val.1 y.val.1 with h|h|h
      · exact (knot_distinct K h (by linarith) a).elim
      · exact h
      exact (knot_distinct K h (by linarith) a.symm).elim
    exact Subtype.ext (Prod.ext first (by linarith))
  have e : piece K l n = range f := by
    ext x
    exact ⟨fun ⟨a,h,r⟩ => ⟨⟨a,h⟩,r⟩,fun ⟨a,r⟩ => ⟨a.val,a.property,r⟩⟩
  rw [e,(cf.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  refine ⟨isCompact_range cf,?_⟩
  intro T sub conn x hx y hy
  exact Prod.ext
    (hd _ (image_subset_iff.mpr (fun _ h => (sub h).1.1))
      (conn.image Prod.fst continuous_fst.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
    (hd _ (image_subset_iff.mpr (fun _ h => (sub h).2))
      (conn.image Prod.snd continuous_snd.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

variable {ι : Type*} [Countable ι]
theorem on_piece (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (x : FrameBase τ) (l : LineParam) (eq : through K (wz K hw hs x) = through K l) :
    ∃ n : ℤ, (K.curve (lineCoordinate K.curve
      (through K (wz K hw hs x)) (start x true)),growth K hw hs x true) ∈ piece K l n := by
  let a := start x true
  let b := a + gap w x true
  let q := lineCoordinate K.curve (through K (wz K hw hs x))
  let n := ⌊2*q a⌋
  refine ⟨n,?_⟩
  have ha := start_mem ht x true
  have hg := gap_mem hs x true
  have on : through K l = axisLine (K.curve a) (K.curve b - K.curve a) :=
    eq.symm.trans (wz_line K hw hs x)
  have qa : q a ∈ collapsed K l := by
    unfold q
    rw [eq]
    refine ⟨a,⟨⟨ha.1,ha.2.trans (by norm_num)⟩,?_⟩,rfl⟩
    rw [mem_preimage,on]
    simp [axisLine]
  have qb : q b ∈ collapsed K l := by
    unfold q
    rw [eq]
    refine ⟨b,⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · unfold b a; linarith [ha.1,hg.1]
    · unfold b a; linarith [ha.2,hg.2]
    rw [mem_preimage,on]
    exact Submodule.subset_span (by simp)
  refine ⟨(q a,q b),⟨⟨qa,?_,?_⟩,qb⟩,rfl⟩
  · change (⌊2*q a⌋ : ℝ)/2 ≤ q a
    linarith [Int.floor_le (2*q a)]
  · change q a ≤ (⌊2*q a⌋ : ℝ)/2 + 1/2
    linarith [Int.lt_floor_add_one (2*q a)]

theorem avoid_lines (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hL : 0 < L) (P : ι → LineParam) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x true * C x = L →
        ∀ i, through K (wz K hw hs x) ≠ through K (P i) := by
  let key (x : FrameBase τ) := (K.curve (lineCoordinate K.curve
    (through K (wz K hw hs x)) (start x true)),growth K hw hs x true)
  have ck : Continuous key :=
    (K.continuous.comp (wz_coordinate_continuous K hw hs (start_continuous true))).prodMk
      (growth_continuous K hw hs true)
  let B := range key
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range ck)
  let S (i : ι × ℤ) := {x : B | x.val ∈ piece K (P i.1) i.2}
  have sc (i) : IsCompact (S i) :=
    ((piece_small K (P i.1) i.2).1.isClosed.preimage continuous_subtype_val).isCompact
  have sd (i) : IsTotallyDisconnected (S i) := by
    apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn Subtype.val_injective
    intro T sub
    exact (piece_small K (P i.1) i.2).2 T (sub.trans (image_preimage_subset _ _))
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun x : B => x.val.2)
    continuous_subtype_val.snd hL S sc sd
  let π : FrameBase τ → B := rangeFactorization key
  have cπ : Continuous π := ck.subtype_mk _
  refine ⟨f ∘ π,f.continuous.comp cπ,?_,fun x => bound (π x),?_⟩
  · intro d u
    change f (π (topEdge d,u)) = f (π (bottom d,u))
    apply congrArg f
    apply Subtype.ext
    change key (topEdge d,u) = key (bottom d,u)
    unfold key
    rw [growth_seam,wz_seam,start_seam,line_add_one,K.periodic]
  intro x hit i eq
  obtain ⟨n,hn⟩ := on_piece K ht hw hs x (P i) eq
  exact avoid (i,n) (π x) hn hit

end
end Tame.Ray.Box

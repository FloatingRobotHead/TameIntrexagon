module

public import Straddling
public import PhysicalKey

@[expose] public section

/-!
# Collinear keys at vanishing first gap

In an auxiliary positive-width box put the second point at the third
instead of the first. Its front growth is then q(W) - q(A). Both real
coordinates are determined by the stored starting positions in each
window, so replacing this growth by zero is injective on the compact
pieces used here. This gives a cover at the actual coalescent key.
-/
namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section

variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)

def boundaryKey (x : FrameBase τ) (l : LineParam) : Data :=
  (lineCode (through K l),0,
   (K.curve (lineCoordinate K.curve (through K l) (start x false)),0),
   (K.curve (lineCoordinate K.curve (through K l) (start x true)),
      increase K l (start x true) (x.2 true).val))

private def eraseGap (d : Data) : Data := (d.1,d.2.1,(d.2.2.1.1,0),d.2.2.2)

private theorem erase_cont : Continuous eraseGap := by
  unfold eraseGap
  fun_prop

private def auxiliary (n : Bool → ℤ) : Set (FrameBase τ) :=
  qWindow K hw hs n ∩ {x | gap w x false = x.1.2.val}

private theorem auxiliary_compact (n : Bool → ℤ) :
    IsCompact (auxiliary (τ := τ) K hw hs n) :=
  ((qWindow_closed K hw hs n).inter (isClosed_eq (gap_continuous w false)
    continuous_fst.snd.subtype_val)).isCompact

private theorem erase_inj (n : Bool → ℤ) :
    InjOn eraseGap (key K hw hs '' auxiliary (τ := τ) K hw hs n) := by
  rintro _ ⟨x,⟨hx,ex⟩,rfl⟩ _ ⟨y,⟨hy,ey⟩,rfl⟩ h
  let q (z : FrameBase τ) (b : Bool) :=
    lineCoordinate K.curve (through K (wz K hw hs z)) (start z b)
  have eq (b : Bool) : q x b = q y b := by
    have p : K.curve (q x b) = K.curve (q y b) := by
      cases b
      · exact congrArg (fun d : Data => d.2.2.1.1) h
      exact congrArg (fun d : Data => d.2.2.2.1) h
    refine within K id strictMono_id (fun _ => rfl) (a := q x b) (b := q y b) ?_ ?_ p
    · unfold q; linarith [(hx b).2,(hy b).1]
    · unfold q; linarith [(hy b).2,(hx b).1]
  have g : growth K hw hs x false = growth K hw hs y false := by
    unfold growth increase
    rw [show gap w x false = x.1.2.val from ex,show gap w y false = y.1.2.val from ey]
    exact congrArg₂ (· - ·) (eq true) (eq false)
  obtain ⟨a,h₁⟩ := Prod.mk.inj h
  obtain ⟨b,h₂⟩ := Prod.mk.inj h₁
  obtain ⟨c,d⟩ := Prod.mk.inj h₂
  exact Prod.ext a (Prod.ext b (Prod.ext (Prod.ext (Prod.mk.inj c).1 g) d))

private theorem erased_small (n : Bool → ℤ) {V : Set Data}
    (c : IsCompact V) (d : IsTotallyDisconnected V) :
    let A := V ∩ key K hw hs '' auxiliary (τ := τ) K hw hs n
    IsCompact (eraseGap '' A) ∧ IsTotallyDisconnected (eraseGap '' A) := by
  intro A
  have ca : IsCompact A := c.inter_right
    (((auxiliary_compact (τ := τ) K hw hs n).image (key_cont K hw hs)).isClosed)
  refine ⟨ca.image erase_cont,?_⟩
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ca
  let f : A → Data := fun x => eraseGap x.val
  have cf : Continuous f := erase_cont.comp continuous_subtype_val
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (erase_inj (τ := τ) K hw hs n x.property.2 y.property.2 h)
  have im : eraseGap '' A = range f := by
    ext z
    exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩
  rw [im,(cf.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun T sub => d T (sub.trans inter_subset_left)

private theorem erased_cover (ht : 0 < τ) (L : Set (Set Space)) (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, gap w x false = x.1.2.val →
        eraseGap (key K hw hs x) ∉ ⋃₀ E → Straddling K hw hs L x := by
  obtain ⟨E,ce,se,cov⟩ := straddling_cover K hw hs ht L cl
  letI : Countable E := ce.to_subtype
  let D (i : E × (Bool → ℤ)) :=
    eraseGap '' (i.1.val ∩ key K hw hs '' auxiliary (τ := τ) K hw hs i.2)
  refine ⟨range D,countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact erased_small K hw hs _ (se _ i.1.property).1 (se _ i.1.property).2
  intro x e miss
  apply cov x
  intro h
  obtain ⟨V,hV,hx⟩ := mem_sUnion.mp h
  obtain ⟨n,hn⟩ := qWindow_cover K hw hs x
  exact miss (mem_sUnion.mpr ⟨D (⟨V,hV⟩,n),mem_range_self _,
    key K hw hs x,⟨hx,x,⟨hn,e⟩,rfl⟩,rfl⟩)

structure BoundaryStraddling (L : Set (Set Space)) (x : FrameBase τ) (l : LineParam) : Prop where
  good : through K l ∉ rationalLines K
  avoids : through K l ∉ L
  crosses : ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K 0 x i ≠ vertices K 0 x j →
    vertices K 0 x i ∈ P → vertices K 0 x j ∈ P →
    Straddles K P (vertices K 0 x j) (clock 0 x i) ∨
      Straddles K P (vertices K 0 x i) (clock 0 x j)

private theorem transfer_boundary {L : Set (Set Space)} {x y : FrameBase τ} {l : LineParam}
    (zero : (x.2 false).val = 0) (rear : (x.2 true).val ∈ Ioo (0:ℝ) 1)
    (on : ∀ k, vertices K 0 x k ∈ through K l)
    (base : y.1 = x.1) (front : gap w y false = y.1.2.val) (back : gap w y true = (x.2 true).val)
    (safe : eraseGap (key K hw hs y) = boundaryKey K x l → Straddling K hw hs L y) :
    BoundaryStraddling K L x l := by
  have st (b) : start y b = start x b := by simp [start,base]
  have e : through K (wz K hw hs y) = through K l := by
    rw [wz_line]
    unfold chord
    rw [back,st]
    have h₂ := on 2
    have h₃ := on 3
    change K.curve (start x true + gap 0 x true) ∈ through K l at h₃
    rw [show gap 0 x true = (x.2 true).val by simp [gap]] at h₃
    exact chord_line h₂ h₃ (knot_distinct K (by linarith [rear.1]) (by linarith [rear.2]))
  have cy : ∀ k, vertices K w y k ∈ through K (wz K hw hs y) := by
    intro k
    rw [e,← clock_vertices]
    fin_cases k
    · change K.curve (start y false) ∈ through K l
      rw [st]; exact on 0
    · change K.curve (start y false + gap w y false) ∈ through K l
      rw [front,base,st]; exact on 2
    · change K.curve (start y true) ∈ through K l
      rw [st]; exact on 2
    change K.curve (start y true + gap w y true) ∈ through K l
    rw [st,back]
    have h := on 3
    change K.curve (start x true + gap 0 x true) ∈ through K l at h
    simpa [gap] using h
  have s := safe (by
    unfold eraseGap key boundaryKey
    simp only [pair,growth,increase,(mark_zero K hw hs y).mpr cy,zero_smul,e,st,back]
    rfl)
  refine ⟨e ▸ s.good cy,e ▸ s.avoids cy,?_⟩
  let index : Fin 4 → Fin 4 := ![0,0,2,3]
  have times (j : Fin 4) : clock w y (index j) = clock 0 x j := by
    fin_cases j
    · exact st false
    · change start y false = start x false + gap 0 x false
      simp [st,gap,zero]
    · exact st true
    change start y true + gap w y true = start x true + gap 0 x true
    simp only [st,back]
    simp [gap]
  have pos (j) : vertices K w y (index j) = vertices K 0 x j := by
    rw [← clock_vertices,times,clock_vertices]
  intro P hp i j ij hi hj
  have h := s.crosses cy P hp (index i) (index j)
  simp only [pos,times] at h
  exact h ij hi hj

theorem physicalKey_boundaryKey (w : ℝ) (x : FrameBase τ) (l : LineParam) :
    physicalKey w (boundaryKey K x l) = boundaryKey K x l := by
  simp [physicalKey,boundaryKey]

private theorem realize_gap {a : ℝ} (hs : w < 1/2) (bounds : a ∈ Icc w (1-w)) :
    ∃ u : Time, w + (1-2*w)*u.val = a := by
  have pos : 0 < 1 - 2*w := by linarith
  refine ⟨⟨(a-w)/(1-2*w),div_nonneg (sub_nonneg.mpr bounds.1) pos.le,
    (div_le_iff₀ pos).mpr (by linarith [bounds.2])⟩,?_⟩
  dsimp
  rw [mul_div_cancel₀ _ pos.ne',add_sub_cancel]

/-- The same list works for every nondegenerate rear gap, without choosing
any positive lower bound on the gap in advance. -/
theorem coalescent_cover (ht : 0 < τ) (L : Set (Set Space)) (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ (x : FrameBase τ) (l : LineParam), (x.2 false).val = 0 →
        (x.2 true).val ∈ Ioo (0:ℝ) 1 → (∀ k, vertices K 0 x k ∈ through K l) →
        boundaryKey K x l ∉ ⋃₀ E → BoundaryStraddling K L x l := by
  let W (n : ℕ) : ℝ := 1/((n:ℝ)+3)
  have hw' (n) : 0 < W n := by unfold W; positivity
  have hs' (n) : W n < 1/2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [(show 0 ≤ (n:ℝ) by positivity)]
  choose E ce se cov using fun n => erased_cover K (hw' n) (hs' n) ht L cl
  refine ⟨⋃ n, E n,countable_iUnion ce,?_,?_⟩
  · intro U hu
    obtain ⟨n,hn⟩ := mem_iUnion.mp hu
    exact se n U hn
  intro x l zero rear on miss
  have pos : 0 < min τ (min (x.2 true).val (1-(x.2 true).val)) :=
    lt_min ht (lt_min rear.1 (sub_pos.mpr rear.2))
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
  have small : W n < min τ (min (x.2 true).val (1-(x.2 true).val)) :=
    lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith : (n:ℝ)+1 < (n:ℝ)+3)) hn
  obtain ⟨h,hg⟩ := lt_min_iff.mp small
  obtain ⟨g,g'⟩ := lt_min_iff.mp hg
  obtain ⟨u,hu⟩ := realize_gap (hs' n) (a := x.1.2.val)
    ⟨h.le.trans x.1.2.property.1,by linarith [x.1.2.property.2]⟩
  obtain ⟨v,hv⟩ := realize_gap (hs' n) (a := (x.2 true).val) ⟨g.le,by linarith⟩
  let y : FrameBase τ := (x.1,fun i => if i then v else u)
  apply transfer_boundary K (hw' n) (hs' n) (y := y) zero rear on rfl hu hv
  intro e
  apply cov n y hu
  rw [e]
  intro bad
  obtain ⟨U,hU,xU⟩ := mem_sUnion.mp bad
  exact miss (mem_sUnion.mpr ⟨U,mem_iUnion.mpr ⟨n,hU⟩,xU⟩)

end
end Tame.Ray.Box.Rear

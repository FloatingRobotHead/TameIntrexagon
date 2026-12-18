module

public import EqualSignsFinish
public import EqualClip
public import EqualTaper
public import EqualTaperCap

@[expose] public section

/-!
# Removing an equal section with opposite end signs

The first displacement changes only very short arcs next to the section.
After this change no new hits occur above the chosen patch. A second,
smaller displacement removes the old hits. The support is confined to
a prescribed open neighborhood and has saturated trace on the original
space of frames.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I : Set Space}

set_option maxHeartbeats 1600000 in
theorem remove (D : ConeTest K) (marked : Marked D)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (hp : P ∈ Support.planes K) (sec : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (records : ∀ x : D.S, (D.base x).val ∈ labelFrames (P,I,I) →
      WithinIntervals K D.w x.val.1 I I ∧ (∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs x.val) P)
    {ε : ℝ} (he : 0 < ε) {O : Set FourPoints} (op : IsOpen O)
    (sub : D.B ∩ labelFrames (P,I,I) ⊆ O) :
    ∃ Z : Set FourPoints, IsCompact Z ∧ Z ⊆ O ∧ D.B ∩ labelFrames (P,I,I) ⊆ interior Z ∧
      D.B ∩ Z = D.B ∩ interior Z ∧
      (∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
        (C ∩ (D.B ∩ Z)).Nonempty → Disjoint C (D.B \ Z)) ∧
      ∃ F : Field, (∀ i, Continuous (F i)) ∧
        (∀ i v s, s ∈ Icc 0 (lastStation K) → ‖F i (v,s)‖ ≤ ε) ∧
        (∀ i v, v ∉ Z → ∀ s, F i (v,s) = 0) ∧
        ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∉ Z := by
  have compact : IsCompact (labelFrames (P,I,I)) := by
    rw [show labelFrames (P,I,I) = sectionBox I from Set.ext fun _ => labelFrames_common]
    exact sectionBox_compact sec (listed_closed hp)
  obtain ⟨V₀,ov₀,lv,Z₀,cz₀,zo,vz,β,beta,bzero,bone⟩ :=
    clip (D.bcompact.isClosed.inter compact.isClosed) op sub
  have near (x : D.S) (inside : (D.base x).val ∈ labelFrames (P,I,I)) :
      D.exactZone E I V₀ ∈ 𝓝 x.val := by
    obtain ⟨_,on,sp⟩ := records x inside
    have cv : Continuous (fun z : TestPoint D.τ => vertices K D.w z.1) :=
      (vertices_continuous K D.w).comp continuous_fst
    have hn : (fun z : TestPoint D.τ => vertices K D.w z.1) ⁻¹' V₀ ∈ 𝓝 x.val :=
      (cv.tendsto x.val) (ov₀.mem_nhds (lv ⟨(D.base x).property,inside⟩))
    exact inter_mem hn
      (D.no_new_near (x := x) E sec marked.reg (labelFrames_common.mp inside) on sp)
  obtain ⟨U,ou,lu,δ,pδ,safe⟩ := D.lift_near compact (D.exactZone E I V₀) near
  let W := U ∩ (V₀ ∪ D.Bᶜ)
  have ow : IsOpen W := ou.inter (ov₀.union D.bcompact.isClosed.isOpen_compl)
  have iw (v : FourPoints) (hv : ∀ j, v j ∈ I) : v ∈ W := by
    have lab : v ∈ labelFrames (P,I,I) := labelFrames_common.mpr hv
    refine ⟨lu lab,?_⟩
    by_cases b : v ∈ D.B
    · exact Or.inl (lv ⟨b,lab⟩)
    exact Or.inr b
  obtain ⟨S,os,is,choosePatch⟩ := marked.patch hp sec ow iw
  have budget : 0 < min ε δ := lt_min he pδ
  obtain ⟨d,pd,bound⟩ := D.shiftFrame_small E.n (half_pos budget)
  obtain ⟨V,ov,iv,vs,r,cr,small,fix,extra,start,stop,out,bdy⟩ :=
    Common.taper sec E ini term pd os is
  obtain ⟨Z,α,patch⟩ := choosePatch V ov iv (subset_closure.trans vs) bdy
  have hb : D.B ∩ Z ⊆ V₀ := fun _ h => (patch.sub h.2).2.resolve_right (fun bad => bad h.1)
  obtain ⟨covered,clopen,saturated⟩ := patch.cap hb vz
  let γ := fun v => α v * β v
  have cg : Continuous γ := patch.cont.mul β.continuous
  have unit (v) : γ v ∈ Icc 0 1 :=
    ⟨mul_nonneg (patch.unit v).1 (beta v).1,
      (mul_le_of_le_one_right (patch.unit v).1 (beta v).2).trans (patch.unit v).2⟩
  have zero (v) (off : v ∉ Z ∩ Z₀) : γ v = 0 := by
    by_cases h : v ∈ Z
    · exact mul_eq_zero_of_right _ (bzero v (fun a => off ⟨h,a⟩))
    exact mul_eq_zero_of_left (patch.zero v h) _
  have one (v) (h : v ∈ V₀) (inside : ∀ j, v j ∈ V) : γ v = 1 := by
    rw [show γ v = α v * β v from rfl,(patch.inside v inside).2,bone v h,one_mul]
  obtain ⟨F,cf,cont,hit,off,C,pc,low⟩ := D.combinedField E seam budget cr
    (fun i x s hs => (bound (fun _ => r) (fun _ => small) i x s hs).le) cg unit zero
  have init := safe (F 0) (fun i v s hs =>
    (low 0 (by simpa using pc) i v s hs).trans (min_le_right _ _))
  have no := D.eliminate_patch E patch sec marked.reg records ov iv ov₀ fix extra start stop out
    one cf hit (fun z hz here => init z hz here.1)
  have smallE : ∀ᶠ e : ℝ in 𝓝 0, |e| < C :=
    (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by simpa using pc)
  obtain ⟨e,pos,sm,free⟩ := (eventually_mem_nhdsWithin.and
    ((smallE.and no).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  exact ⟨Z ∩ Z₀,patch.compact.inter_right cz₀,fun _ h => zo h.2,covered,clopen,saturated,
    F e,cont e,fun i v s hs => (low e sm i v s hs).trans (min_le_left _ _),
    fun i v h s => off i v h e s,fun z hz h => free pos z hz h.1⟩

end
end Tame.Ray.Box.ConeTest

module

public import IntervalSquares

@[expose] public section

/-!
# A coalescent frame at every prescribed rear level

Keep the second level fixed and take the first to zero. The first physical
gap tends to zero uniformly over the charts. The rear gap stays away from
both endpoints by the face bounds. Compactness gives a limiting physical
frame and a limiting line, without needing continuity of a choice of lift
of the line through the seam.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split Metric
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {d : PinData K L}

/-- The sequence consists of actual test records. It may change boxes
as the first level approaches zero. -/
def RearApproach (d : PinData K L) (n : ℕ) (x : FrameBase d.τ) (l : LineParam) : Prop :=
  ∃ (a : ℕ → ℕ) (q : ℕ → PairLevel) (z : ℕ → TestPoint d.τ),
    (∀ j, q j ∈ levelsIn (d.lo (a j)) d.H ∧ z j ∈ d.S (a j) (q j) ∧
      vertices K (d.W (a j)) (z j).1 ∈ d.B ∧ q j true = d.T n true) ∧
    Tendsto (fun j => q j false) atTop (𝓝 0) ∧
    Tendsto (fun j => Rear.physicalFrame (d.hw (a j)) (d.hs (a j)) (z j).1) atTop (𝓝 x) ∧
    Tendsto (fun j => wz K (d.hw (a j)) (d.hs (a j)) (z j).1) atTop (𝓝 l)

private theorem small_record (d : PinData K L) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (a : ℕ) (q : PairLevel) (z : TestPoint d.τ),
      (q ∈ levelsIn (d.lo a) d.H ∧ z ∈ d.S a q ∧ vertices K (d.W a) z.1 ∈ d.B ∧
        q true = d.T n true) ∧ q false ∈ Ioc 0 ε ∧ gap (d.W a) z.1 false < ε := by
  obtain ⟨δ,hδ,shrink⟩ := d.shrink n ε he
  let r := min (min ε d.H) (δ/2)
  have hr : 0 < r := lt_min (lt_min he d.hH) (half_pos hδ)
  have re : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have rh : r ≤ d.H := (min_le_left _ _).trans (min_le_right _ _)
  have rd : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let q : PairLevel := fun i => if i then d.T n true else r
  have ok (i) : q i ∈ Ioc 0 d.H := by
    cases i
    · exact ⟨hr,rh⟩
    exact d.inside n true
  obtain ⟨a,ha⟩ := d.truncation ok
  obtain ⟨z,hz,b⟩ := d.hits a q ha
  have eq := (d.eqs a q ha z hz).1
  refine ⟨a,q,z,⟨ha,hz,b,rfl⟩,⟨hr,re⟩,shrink a z.1 (eq true) ?_⟩
  rw [eq false]
  exact ⟨hr,rd⟩

theorem PinData.rear_sequence (d : PinData K L) (n : ℕ) :
    ∃ (x : FrameBase d.τ) (l : LineParam), RearApproach d n x l ∧ (x.2 false).val = 0 := by
  let ε (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
  have ep (j) : 0 < ε j := by unfold ε; positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a q z recs bd gapbd using fun j => small_record d n (ε j) (ep j)
  let seq (j : ℕ) : FrameBase d.τ × LineParam :=
    (Rear.physicalFrame (d.hw (a j)) (d.hs (a j)) (z j).1,
      wz K (d.hw (a j)) (d.hs (a j)) (z j).1)
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨⟨x,l⟩,φ,mono,con⟩ := CompactSpace.tendsto_subseq seq
  have eps := lim.comp mono.tendsto_atTop
  refine ⟨x,l,⟨a ∘ φ,q ∘ φ,z ∘ φ,fun j => recs (φ j),?_,con.fst_nhds,con.snd_nhds⟩,?_⟩
  · exact tendsto_const_nhds.squeeze eps (fun j => (bd (φ j)).1.le) (fun j => (bd (φ j)).2)
  have cc : Continuous (fun y : FrameBase d.τ × LineParam => (y.1.2 false).val) :=
    ((continuous_apply false).comp continuous_fst.snd).subtype_val
  have val := (cc.tendsto (x,l)).comp con
  have gz : Tendsto (fun j => ((seq (φ j)).1.2 false).val) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze eps (fun j => ((seq (φ j)).1.2 false).property.1)
      (fun j => (gapbd (φ j)).le)
  exact tendsto_nhds_unique val gz

private theorem incidence_closed (K : Knot) (τ : ℝ) (i : Fin 4) :
    IsClosed {y : FrameBase τ × LineParam | vertices K 0 y.1 i ∈ through K y.2} := by
  have ca : Continuous (fun y : FrameBase τ × LineParam => K.curve y.2.1.val) :=
    K.continuous.comp continuous_snd.fst.subtype_val
  have cv : Continuous (fun y : FrameBase τ × LineParam => y.2.2.val) :=
    continuous_snd.snd.subtype_val
  have nz (y : FrameBase τ × LineParam) : y.2.2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  simp_rw [through,(axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
  exact isClosed_eq (lineCode_eval_continuous ca cv nz
    ((continuous_apply i).comp ((vertices_continuous K 0).comp continuous_fst))) continuous_const

theorem BoundaryControl.rear_limit (ctrl : BoundaryControl d) (n : ℕ) :
    ∃ (x : FrameBase d.τ) (l : LineParam), RearApproach d n x l ∧ (x.2 false).val = 0 ∧
      (x.2 true).val ∈ Ioo (0:ℝ) 1 ∧ vertices K 0 x ∈ d.B ∧
      vertices K 0 x 2 ∈ through K l ∧ vertices K 0 x 3 ∈ through K l ∧
      ((∀ i, vertices K 0 x i ∈ through K l) → Rear.BoundaryStraddling K L x l) := by
  obtain ⟨x,l,⟨a,q,z,records,jf,xf,lf⟩,zero⟩ := d.rear_sequence n
  let u (j) := (z j).1
  let v (j) := Rear.physicalFrame (d.hw (a j)) (d.hs (a j)) (u j)
  have eq (j) : growth K (d.hw (a j)) (d.hs (a j)) (u j) true * d.C (a j) true (u j) =
      d.T n true :=
    ((d.eqs _ _ (records j).1 _ (records j).2.1).1 true).trans (records j).2.2.2
  obtain ⟨r,hr,_,face⟩ := gap_faces K (d.inside n true).1 d.hH'
  have keep (j) : ((v j).2 true).val ∈ Icc r (1-r) := by
    have b := face (wz K (d.hw (a j)) (d.hs (a j)) (u j)) _ (start_mem d.ht (u j) true)
      (gap (d.W (a j)) (u j) true) ((v j).2 true).property _ (d.bc (a j) true (u j))
    refine ⟨(lt_of_not_ge (fun h => (b.1 h).ne (eq j))).le,?_⟩
    exact (lt_of_not_ge (fun h => (b.2 h).not_ge ((eq j).le.trans (d.inside n true).2))).le
  have cv : Continuous (fun y : FrameBase d.τ => (y.2 true).val) :=
    ((continuous_apply true).comp continuous_snd).subtype_val
  have b : (x.2 true).val ∈ Icc r (1-r) :=
    isClosed_Icc.mem_of_tendsto ((cv.tendsto x).comp xf) (Eventually.of_forall keep)
  have rear : (x.2 true).val ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_le b.1,by linarith [b.2]⟩
  have ev (j) : vertices K 0 (v j) = vertices K (d.W (a j)) (u j) := by
    simp [v,vertices,gap,Rear.physicalFrame]
  refine ⟨x,l,⟨a,q,z,records,jf,xf,lf⟩,zero,rear,?_,?_,?_,ctrl.at_limit n (a := a) (x := u) xf lf
    (Eventually.of_forall eq) zero rear⟩
  · apply d.cb.isClosed.mem_of_tendsto (((vertices_continuous K 0).tendsto x).comp xf)
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v j) ∈ d.B
    rw [ev]
    exact (records j).2.2.1
  · apply (incidence_closed K d.τ 2).mem_of_tendsto (xf.prodMk_nhds lf)
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v j) 2 ∈ through K (wz K (d.hw (a j)) (d.hs (a j)) (u j))
    rw [ev,wz_line]
    change K.curve (start (u j) true) - K.curve (start (u j) true) ∈
      Submodule.span ℝ {chord K (d.W (a j)) (u j)}
    rw [sub_self]
    exact Submodule.zero_mem _
  apply (incidence_closed K d.τ 3).mem_of_tendsto (xf.prodMk_nhds lf)
  apply Eventually.of_forall
  intro j
  change vertices K 0 (v j) 3 ∈ through K (wz K (d.hw (a j)) (d.hs (a j)) (u j))
  rw [ev,wz_line]
  change chord K (d.W (a j)) (u j) ∈ Submodule.span ℝ {chord K (d.W (a j)) (u j)}
  exact Submodule.subset_span (mem_singleton _)

end
end Tame.Ray.Box

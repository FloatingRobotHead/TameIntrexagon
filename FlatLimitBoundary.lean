module

public import ShapeBoundary
public import SweepTripleFinal

@[expose] public section

/-! Compactness along a diagonal of actual records, including their rear lines.
The width of the box may vary. We transport physical frames to the common
annulus before taking a limit. -/
namespace Tame.Ray.Box.FlatLimit
open Set Topology Filter Split Metric
noncomputable section
variable {K : Knot} {R : ℕ → ConeTest K} {T : ℕ → PairLevel}

def castFrameForFlatLimit {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) : FrameBase τ' := e ▸ x

private theorem castFrame_eq {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) (l : LineParam) :
    (castFrameForFlatLimit e x).2 = x.2 ∧ vertices K 0 (castFrameForFlatLimit e x) = vertices K 0 x ∧
      Rear.freeKey K (castFrameForFlatLimit e x,l) = Rear.freeKey K (x,l) := by
  subst τ'
  exact ⟨rfl,rfl,rfl⟩

def atZero (s : Series T R) (j : ℕ) (z : (R j).S) : FrameBase (R 0).τ :=
  castFrameForFlatLimit (s.common j).1 (Rear.physicalFrame (R j).hw (R j).hs z.val.1)

theorem atZero_gap (s : Series T R) (j : ℕ) (z : (R j).S) (i : Bool) :
    ((atZero s j z).2 i).val = gap (R j).w z.val.1 i := by
  unfold atZero
  rw [(castFrame_eq (K := K) (s.common j).1 _ (wz K (R j).hw (R j).hs z.val.1)).1]
  rfl

theorem atZero_vertices (s : Series T R) (j : ℕ) (z : (R j).S) :
    vertices K 0 (atZero s j z) = vertices K (R j).w z.val.1 := by
  unfold atZero
  rw [(castFrame_eq (K := K) (s.common j).1 _ (wz K (R j).hw (R j).hs z.val.1)).2.1]
  simp [vertices,gap,Rear.physicalFrame]

private theorem atZero_key (s : Series T R) (j : ℕ) (z : (R j).S) :
    Rear.physicalKey (R j).w (Rear.key K (R j).hw (R j).hs z.val.1) =
      Rear.freeKey K (atZero s j z,wz K (R j).hw (R j).hs z.val.1) := by
  rw [Rear.physicalKey_formula]
  exact (castFrame_eq (K := K) (s.common j).1 _ _).2.2.symm

private theorem row_incidence_closed (K : Knot) (τ : ℝ) (i : Fin 4) :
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

variable {budget : ℕ → ℝ} {L : Set (Set Space)} {H : ℝ}

private theorem row_front (h : Controlled (tripleLevels H) R budget L)
    (m : ℕ) (n j : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (z : ∀ k, (R (cell m (n k) (j k))).S) :
    Tendsto (fun k => ((atZero h.toSeries (cell m (n k) (j k)) (z k)).2 false).val) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,shrink⟩ := h.shrink (cell m (n 0) (j 0)) ε he
  have rate0 : Tendsto (fun k => rate H (Nat.pair (n k) (j k))) atTop (𝓝 0) :=
    (rate_tendsto H).comp (tendsto_atTop_mono (fun k => Nat.left_le_pair (n k) (j k)) hn)
  filter_upwards [rate0.eventually (gt_mem_nhds hd)] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((atZero h.toSeries _ (z k)).2 false).property.1,
    atZero_gap]
  exact shrink (cell m (n k) (j k)) (by simp) (by simpa using hk) _ (z k).property

private theorem row_rear (h : Controlled (tripleLevels H) R budget L)
    (pos : 0 < H) (small : H < 3/4) (m : ℕ) (n j : ℕ → ℕ)
    (z : ∀ k, (R (cell m (n k) (j k))).S) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, ((atZero h.toSeries (cell m (n k) (j k)) (z k)).2 true).val ∈ Icc r (1-r) := by
  obtain ⟨r,hr,_,face⟩ := gap_faces K (rate_pos pos m) small
  refine ⟨r,hr,?_⟩
  intro k
  let j := cell m (n k) (j k)
  let D := R j
  let y := (z k).val.1
  have eq : growth K D.hw D.hs y true * D.C true y = rate H m :=
    ((z k).property.1 true).trans ((congrFun (h.levels j) true).trans (tripleLevels_second _ _ _ _))
  have le : rate H m ≤ H := div_le_self pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have b := face (wz K D.hw D.hs y) _ (start_mem D.ht y true)
    (gap D.w y true) ((Rear.physicalFrame D.hw D.hs y).2 true).property _ ((h.marked j).bc true y)
  rw [atZero_gap]
  refine ⟨(lt_of_not_ge (fun a => (b.1 a).ne eq)).le,?_⟩
  exact (lt_of_not_ge (fun a => (b.2 a).not_ge (eq.le.trans le))).le

theorem diagonal_limit (h : Controlled (tripleLevels H) R budget L)
    (pos : 0 < H) (small : H < 3/4) (m : ℕ) (n j : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (z : ∀ k, (R (cell m (n k) (j k))).S) :
    ∃ (φ : ℕ → ℕ) (x : FrameBase (R 0).τ) (l : LineParam),
      StrictMono φ ∧
      Tendsto (fun i => atZero h.toSeries (cell m (n (φ i)) (j (φ i))) (z (φ i))) atTop (𝓝 x) ∧
      Tendsto (fun i => wz K (R (cell m (n (φ i)) (j (φ i)))).hw (R (cell m (n (φ i)) (j (φ i)))).hs
        (z (φ i)).val.1) atTop (𝓝 l) ∧
      (x.2 false).val = 0 ∧ (x.2 true).val ∈ Ioo (0:ℝ) 1 ∧
      vertices K 0 x 2 ∈ through K l ∧ vertices K 0 x 3 ∈ through K l ∧
      ((∀ i, vertices K 0 x i ∈ through K l) → Rear.BoundaryStraddling K L x l) := by
  let a (k : ℕ) := cell m (n k) (j k)
  let u (k) := (z k).val.1
  let v (k) := atZero h.toSeries (a k) (z k)
  let w (k) := wz K (R (a k)).hw (R (a k)).hs (u k)
  let seq (k) := (v k,w k)
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨⟨x,l⟩,φ,mono,con⟩ := CompactSpace.tendsto_subseq seq
  have cv (i : Bool) : Continuous (fun y : FrameBase (R 0).τ => (y.2 i).val) :=
    ((continuous_apply i).comp continuous_snd).subtype_val
  have zero : (x.2 false).val = 0 := tendsto_nhds_unique
    (((cv false).tendsto x).comp con.fst_nhds) ((row_front h m n j hn z).comp mono.tendsto_atTop)
  obtain ⟨r,hr,keep⟩ := row_rear h pos small m n j z
  have b : (x.2 true).val ∈ Icc r (1-r) :=
    isClosed_Icc.mem_of_tendsto (((cv true).tendsto x).comp con.fst_nhds)
      (Eventually.of_forall (fun j => keep (φ j)))
  have rear : (x.2 true).val ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_le b.1,by linarith [b.2]⟩
  refine ⟨φ,x,l,mono,con.fst_nhds,con.snd_nhds,zero,rear,?_,?_,?_⟩
  · apply (row_incidence_closed K (R 0).τ 2).mem_of_tendsto con
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v (φ j)) 2 ∈ through K (w (φ j))
    unfold v w
    rw [atZero_vertices,wz_line]
    change K.curve (start (u (φ j)) true) - K.curve (start (u (φ j)) true) ∈
      Submodule.span ℝ {chord K (R (a (φ j))).w (u (φ j))}
    rw [sub_self]
    exact Submodule.zero_mem _
  · apply (row_incidence_closed K (R 0).τ 3).mem_of_tendsto con
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v (φ j)) 3 ∈ through K (w (φ j))
    unfold v w
    rw [atZero_vertices,wz_line]
    change chord K (R (a (φ j))).w (u (φ j)) ∈
      Submodule.span ℝ {chord K (R (a (φ j))).w (u (φ j))}
    exact Submodule.subset_span (mem_singleton _)
  intro on
  apply h.boundary (a 0) x l zero rear on
  have lim := ((Rear.freeKey_cont K).tendsto (x,l)).comp con
  rw [Rear.freeKey_boundary K zero on] at lim
  apply mem_closure_of_tendsto lim
  apply Eventually.of_forall
  intro j
  refine ⟨a (φ j),u (φ j),?_,atZero_key h.toSeries _ (z (φ j))⟩
  exact ((z (φ j)).property.1 true).trans ((congrFun (h.levels _) true).trans (by simp [a]))

end
end Tame.Ray.Box.FlatLimit

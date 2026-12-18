module

public import RearMany

@[expose] public section

/-!
# Rear data shared by different box widths

The two stored gap parameters are multiplied by the mark. Change them
to the actual parameter gaps, still multiplied by the mark. The change
is injective at a fixed width, and all widths now have one compact
target. A zero-length limiting chord need not have a preferred line,
so the compact target allows an independent line parameter.
-/
namespace Tame.Ray.Box.Rear
open Set Metric
noncomputable section

def physicalKey (w : ℝ) (d : Data) : Data :=
  (d.1, (d.2.1.1, d.2.1.2.1, d.2.1.2.2.1,
    w * d.2.1.1 + (1-2*w) * d.2.1.2.2.2.1,
    w * d.2.1.1 + (1-2*w) * d.2.1.2.2.2.2), d.2.2)

theorem physicalKey_cont (w : ℝ) : Continuous (physicalKey w) := by
  unfold physicalKey
  fun_prop

theorem physicalKey_inj {w : ℝ} (hs : w < 1/2) : Function.Injective (physicalKey w) := by
  rintro ⟨l,⟨m,a,b,c,d⟩,p⟩ ⟨l',⟨m',a',b',c',d'⟩,p'⟩ h
  have hn : 1-2*w ≠ 0 := by linarith
  simp only [physicalKey, Prod.mk.injEq] at h
  obtain ⟨rfl,⟨rfl,rfl,rfl,hc,hd⟩,rfl⟩ := h
  rw [mul_left_cancel₀ hn (add_left_cancel hc),mul_left_cancel₀ hn (add_left_cancel hd)]

theorem physicalKey_read (w : ℝ) (i : Bool) (d : Data) :
    readGap i (physicalKey w d) = readGap i d := by
  cases i <;> rfl

variable (K : Knot) {τ w : ℝ}

def freeMark (z : FrameBase τ × LineParam) : ℝ :=
  ∑ j, lineCode (through K z.2) (vertices K 0 z.1 j)

def freePair (z : FrameBase τ × LineParam) (i : Bool) :=
  (K.curve (lineCoordinate K.curve (through K z.2) (start z.1 i)),
    increase K z.2 (start z.1 i) (z.1.2 i).val)

def freeKey (z : FrameBase τ × LineParam) : Data :=
  (lineCode (through K z.2),
    (freeMark K z, freeMark K z •
      (K.curve z.1.1.1.val,z.1.1.2.val,(z.1.2 false).val,(z.1.2 true).val)),
    freePair K z false, freePair K z true)

theorem freeKey_cont : Continuous (freeKey K (τ := τ)) := by
  have ca : Continuous (fun z : FrameBase τ × LineParam => K.curve z.2.1.val) :=
    K.continuous.comp continuous_snd.fst.subtype_val
  have cv : Continuous (fun z : FrameBase τ × LineParam => z.2.2.val) :=
    continuous_snd.snd.subtype_val
  have nz (z : FrameBase τ × LineParam) : z.2.2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  have cl := lineCode_continuous ca cv nz
  have cm : Continuous (freeMark K (τ := τ)) := by
    unfold freeMark
    apply continuous_finsetSum
    intro j _
    exact lineCode_eval_continuous ca cv nz
      ((continuous_apply j).comp ((vertices_continuous K 0).comp continuous_fst))
  have cp (i : Bool) : Continuous (fun z : FrameBase τ × LineParam => freePair K z i) := by
    have st : Continuous (fun z : FrameBase τ × LineParam => start z.1 i) :=
      (start_continuous i).comp continuous_fst
    have g : Continuous (fun z : FrameBase τ × LineParam => (z.1.2 i).val) :=
      ((continuous_apply i).comp continuous_fst.snd).subtype_val
    have q := (line_normalization K).2
    have a := q.comp (continuous_snd.prodMk st)
    exact (K.continuous.comp a).prodMk ((q.comp (continuous_snd.prodMk (st.add g))).sub a)
  have cr : Continuous (fun z : FrameBase τ × LineParam =>
      (K.curve z.1.1.1.val,z.1.1.2.val,(z.1.2 false).val,(z.1.2 true).val)) :=
    (K.continuous.comp continuous_fst.fst.fst.subtype_val).prodMk
      (continuous_fst.fst.snd.subtype_val.prodMk
        ((((continuous_apply false).comp continuous_fst.snd).subtype_val).prodMk
          ((continuous_apply true).comp continuous_fst.snd).subtype_val))
  exact cl.prodMk ((cm.prodMk (cm.smul cr)).prodMk ((cp false).prodMk (cp true)))

def physicalFrame (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : FrameBase τ :=
  (x.1,fun i => ⟨gap w x i, hw.le.trans (gap_mem hs x i).1,
    (gap_mem hs x i).2.trans (sub_le_self _ hw.le)⟩)

theorem physicalKey_formula (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    physicalKey w (key K hw hs x) =
      freeKey K (physicalFrame hw hs x, wz K hw hs x) := by
  have ev : vertices K 0 (physicalFrame hw hs x) = vertices K w x := by
    simp [vertices, gap, physicalFrame]
  have em : freeMark K (physicalFrame hw hs x, wz K hw hs x) = mark K hw hs x := by
    simp only [freeMark,ev,mark]
  unfold freeKey
  rw [em]
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · change w * mark K hw hs x + (1-2*w) * (mark K hw hs x * (x.2 false).val) =
      mark K hw hs x * gap w x false
    unfold gap
    ring
  change w * mark K hw hs x + (1-2*w) * (mark K hw hs x * (x.2 true).val) =
    mark K hw hs x * gap w x true
  unfold gap
  ring

theorem physicalKey_compact (τ : ℝ) :
    ∃ B : Set Data, IsCompact B ∧
      ∀ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
        physicalKey w (key K hw hs x) ∈ B := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨range (freeKey K (τ := τ)), isCompact_range (freeKey_cont K),?_⟩
  intro w hw hs x
  exact ⟨_,(physicalKey_formula K hw hs x).symm⟩

theorem physicalKey_eq {w' : ℝ}
    (hw : 0 < w) (hs : w < 1/2) (hw' : 0 < w') (hs' : w' < 1/2)
    {x y : FrameBase τ} (base : x.1 = y.1) (g : ∀ i, gap w x i = gap w' y i) :
    physicalKey w (key K hw hs x) = physicalKey w' (key K hw' hs' y) := by
  have f : physicalFrame hw hs x = physicalFrame hw' hs' y :=
    Prod.ext base (funext fun i => Subtype.ext (g i))
  have s : start x true = start y true := by simp only [start,base]
  have e : chord K w x = chord K w' y := by rw [chord,chord,s,g]
  have l : wz K hw hs x = wz K hw' hs' y := by
    refine Prod.ext (congrArg wrap s) (Subtype.ext ?_)
    change ‖chord K w x‖⁻¹ • chord K w x = ‖chord K w' y‖⁻¹ • chord K w' y
    rw [e]
  rw [physicalKey_formula,physicalKey_formula,f,l]

end
end Tame.Ray.Box.Rear

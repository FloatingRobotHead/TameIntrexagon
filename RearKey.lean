module

public import RearDefs

@[expose] public section

/-!
We retain both starting q-coordinates modulo one, both increases,
and the line. Away from collinearity we also keep the frame scaled by
its total distance to the rear line. Thus all frame data are recovered
on a half-turn unless the whole frame lies on a rationally listed line.
-/
namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)

def mark (x : FrameBase τ) :=
  ∑ j, lineCode (through K (wz K hw hs x)) (vertices K w x j)

theorem mark_cont : Continuous (mark K hw hs (τ := τ)) := by
  unfold mark
  apply continuous_finsetSum
  intro j _
  simp_rw [wz_line]
  exact lineCode_eval_continuous (K.continuous.comp (start_continuous true))
    (chord_continuous K w) (chord_ne K hw hs) ((continuous_apply j).comp (vertices_continuous K w))

theorem mark_zero (x : FrameBase τ) :
    mark K hw hs x = 0 ↔ ∀ j, vertices K w x j ∈ through K (wz K hw hs x) := by
  have hn (j) : 0 ≤ lineCode (through K (wz K hw hs x)) (vertices K w x j) := Metric.infDist_nonneg
  unfold mark
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)]
  simp only [Finset.mem_univ,true_implies,lineCode,
    (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _),through]

abbrev Data := (Space → ℝ) × (ℝ × (Space × ℝ × ℝ × ℝ)) × (Space × ℝ) × (Space × ℝ)

def pair (x : FrameBase τ) (i : Bool) :=
  (K.curve (lineCoordinate K.curve (through K (wz K hw hs x)) (start x i)), growth K hw hs x i)

def key (x : FrameBase τ) : Data :=
  (lineCode (through K (wz K hw hs x)),
    (mark K hw hs x, mark K hw hs x • (K.curve x.1.1.val,x.1.2.val,(x.2 false).val,(x.2 true).val)),
     pair K hw hs x false, pair K hw hs x true)

theorem key_cont : Continuous (key K hw hs (τ := τ)) := by
  have cp (i : Bool) : Continuous (fun x : FrameBase τ => pair K hw hs x i) :=
    (K.continuous.comp (wz_coordinate_continuous K hw hs (start_continuous i))).prodMk
      (growth_continuous K hw hs i)
  have cl : Continuous (fun x : FrameBase τ => lineCode (through K (wz K hw hs x))) := by
    simp_rw [wz_line]
    exact lineCode_continuous (K.continuous.comp (start_continuous true))
      (chord_continuous K w) (chord_ne K hw hs)
  have cm := mark_cont K hw hs (τ := τ)
  exact cl.prodMk ((cm.prodMk (cm.smul ((K.continuous.comp continuous_fst.fst.subtype_val).prodMk
    (continuous_fst.snd.subtype_val.prodMk ((((continuous_apply false).comp continuous_snd).subtype_val).prodMk
      ((continuous_apply true).comp continuous_snd).subtype_val))))).prodMk ((cp false).prodMk (cp true)))

theorem key_seam (d : Icc τ (1-τ)) (u : Bool → Time) :
    key K hw hs (topEdge d,u) = key K hw hs (bottom d,u) := by
  have c : K.curve 1 = K.curve 0 := by simpa using K.periodic 0
  have cp (i) : pair K hw hs (topEdge d,u) i = pair K hw hs (bottom d,u) i := by
    unfold pair
    rw [growth_seam,wz_seam,start_seam,line_add_one,K.periodic]
  unfold key mark
  rw [cp,cp,wz_seam,vertices_seam]
  simp only [topEdge,bottom,c]

def half (τ : ℝ) (i : Bool) : Set (FrameBase τ) :=
  if i then {x | x.1.1.val ≤ 1/2} else {x | 1/2 ≤ x.1.1.val}

theorem closedHalf (τ : ℝ) (i : Bool) : IsClosed (half τ i) := by
  cases i
  · exact isClosed_le continuous_const continuous_fst.fst.subtype_val
  · exact isClosed_le continuous_fst.fst.subtype_val continuous_const

theorem strictQ (l : LineParam) (good : through K l ∉ rationalLines K) :
    StrictMono (lineCoordinate K.curve (through K l)) := by
  obtain ⟨_,_,mono,eq⟩ := lineCoordinate_properties K.continuous
    (axisLine_closed (K.curve l.1) l.2) (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  intro a b ab
  exact (mono ab.le).lt_of_ne (fun e => good (rational_of_arc K l ab ((eq a b ab).mp e)))

theorem within (f : ℝ → ℝ) (hf : StrictMono f) (shift : ∀ t, f (t+1) = f t + 1)
    {a b : ℝ} (ab : a < b+1) (ba : b < a+1) (e : K.curve (f a) = K.curve (f b)) : a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact (knot_distinct K (hf l) ((shift a) ▸ hf ba) e).elim
  · exact l
  exact (knot_distinct K (hf l) ((shift b) ▸ hf ab) e.symm).elim

theorem recover (ht : 0 < τ) (i : Bool) {x y : FrameBase τ} (hx : x ∈ half τ i)
    (hy : y ∈ half τ i) (good : GoodRear K hw hs x)
    (eq : key K hw hs x = key K hw hs y) : x = y := by
  have near : x.1.1.val < y.1.1.val + 1 ∧ y.1.1.val < x.1.1.val + 1 := by
    cases i <;> simp only [half, Bool.false_eq_true,if_false,if_true,mem_setOf_eq] at hx hy <;>
      constructor <;> linarith [x.1.1.property.1,x.1.1.property.2,y.1.1.property.1,y.1.1.property.2]
  obtain ⟨line,eq'⟩ := Prod.mk.inj eq
  obtain ⟨me,pe⟩ := Prod.mk.inj eq'
  obtain ⟨m,raw⟩ := Prod.mk.inj me
  by_cases zero : mark K hw hs x = 0
  · have same := lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) line
    let f := lineCoordinate K.curve (through K (wz K hw hs x))
    have mono : StrictMono f := strictQ K _ (good ((mark_zero K hw hs x).mp zero))
    have fe (b : Bool) : K.curve (f (start x b)) = K.curve (f (start y b)) ∧
        f (start x b + gap w x b) - f (start x b) =
        f (start y b + gap w y b) - f (start y b) := by
      have p : pair K hw hs x b = pair K hw hs y b := by
        cases b
        · exact (Prod.mk.inj pe).1
        · exact (Prod.mk.inj pe).2
      unfold pair growth increase at p
      rw [← show through K (wz K hw hs x) = through K (wz K hw hs y) from same] at p
      exact Prod.mk.inj p
    have one : ∀ t, f (t+1) = f t + 1 := line_add_one K _
    have a : x.1.1.val = y.1.1.val := within K f mono one near.1 near.2 (fe false).1
    have b : x.1.1.val+x.1.2.val = y.1.1.val+y.1.2.val :=
      within K f mono one (by linarith [x.1.2.property.2,y.1.2.property.1])
        (by linarith [y.1.2.property.2,x.1.2.property.1]) (fe true).1
    refine Prod.ext (Prod.ext (Subtype.ext a) (Subtype.ext (by linarith))) ?_
    funext j
    have e : start x j = start y j := by cases j; exact a; exact b
    have sep := (fe j).2
    rw [e] at sep
    have gaps := add_left_cancel (mono.injective (sub_left_inj.mp sep))
    exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel gaps))
  rw [← m] at raw
  have e := smul_right_injective _ zero raw
  obtain ⟨e₁,e'⟩ := Prod.mk.inj e
  obtain ⟨e₂,e''⟩ := Prod.mk.inj e'
  obtain ⟨e₃,e₄⟩ := Prod.mk.inj e''
  have a := within K id strictMono_id (fun _ => rfl) near.1 near.2 e₁
  refine Prod.ext (Prod.ext (Subtype.ext a) (Subtype.ext e₂)) ?_
  funext j
  cases j; exact Subtype.ext e₃; exact Subtype.ext e₄

end
end Tame.Ray.Box.Rear

module

public import RearMargin
public import FullArcMarked
public import CommonNarrow
public import SweepTripleRaw

@[expose] public section

/-! A single sequence preserves the direction, the exact signed positions,
the actual curve lifts and the recovered pentagons. The choices of the
recovery radius and middle scale are made before the inner index. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}

def projected (A : ScaleArray K L) {m k : ℕ} (rev : Bool) (z : (A.test m 0 k).S) :=
  if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1

structure Stage (A : ScaleArray K L) (E : PlaneEquation A.P) (a b : ℝ) (rev : Bool)
    {m k : ℕ} (z : (A.test m 0 k).S) (x : Fin 4 → ℝ) : Prop where
  far : FarRecord A E a b (A.p m) rev z
  precise : accurate A m 0 k
  gap : |A.clock6 z 1 - A.clock6 z 0| < A.p m
  lifts : LiftedRecord A E a b rev z (x 0) (x 1) (x 2) (x 3)
  rebuilt : let q := projected A rev z
            ∃ v, dist v q < A.p m ∧ v 0 = q 0 ∧ v 4 = q 4 ∧
              ScaleArray.Cluster.Rebuilt (K := K) E (!rev) v ∧
                K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧
                (K.curve (q 3) ∉ K.activeImage A.P → K.curve (v 3) ∉ K.activeImage A.P) ∧
                Triangle.Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m 0)

theorem FarRows.stages (rows : FarRows A E a b) (no : ¬ HasTrefoilHexagon K)
    {ε : ℝ} (margin : ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
      ∀ z : (A.test m n k).S, ε ≤ |A.clock6 z 5 - A.clock6 z 4|) :
    ∀ᶠ m in atTop, ∃ (k : ℕ) (rev : Bool) (z : (A.test m 0 k).S) (x : Fin 4 → ℝ),
      Stage A E a b rev z x ∧ ε ≤ A.clock6 z 5 - A.clock6 z 4 := by
  filter_upwards [rows,A.ready,margin] with m row ready blue
  have pos := (A.sizes m 0).1
  obtain ⟨k,⟨rev,_,z,h⟩,recov,acc,gap,late⟩ :=
    ((row 0 _ pos).and ((far_narrow ready no 0 E pos).and
      ((row_accurate A m 0).and ((A.gap_zero m 0 _ pos).and (blue 0))))).exists
  obtain ⟨r,s,t,v,lift⟩ := h.2.2.2
  have ord : StrictMono (A.clock6 z) := ((A.control.marked _).reg.real z.val z.property).fit.order
  have d := late z
  rw [abs_of_pos (sub_pos.mpr (ord (by decide : (4:Fin 6) < 5)))] at d
  refine ⟨k,rev,z,![r,s,t,v],⟨h,acc,?_,lift,(recov rev z h.1).2⟩,d⟩
  let D := A.test m 0 k
  change |z.val.1.1.1.val + (Split.offset D.hw D.hs z.val.1 false).val -
    z.val.1.1.1.val| < A.p m
  rw [add_sub_cancel_left,abs_of_nonneg (Split.offset D.hw D.hs z.val.1 false).property.1]
  exact gap z

private theorem fixed_direction (v : ℕ → Bool) :
    ∃ (φ : ℕ → ℕ) (b : Bool), StrictMono φ ∧ ∀ i, v (φ i) = b := by
  obtain ⟨b,_,φ,mono,cv⟩ := isCompact_univ.tendsto_subseq (x := v) (fun _ => mem_univ _)
  have ev : ∀ᶠ i in atTop, v (φ i) = b :=
    cv.eventually ((isOpen_discrete ({b} : Set Bool)).mem_nhds rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  have tail : StrictMono (fun i : ℕ => N+i) := fun _ _ lt => Nat.add_lt_add_left lt N
  exact ⟨φ ∘ (fun i => N+i),b,mono.comp tail,fun i => hN _ (Nat.le_add_right _ _)⟩

private theorem Stage.bounds {m k : ℕ} {z : (A.test m 0 k).S} {x : Fin 4 → ℝ}
    (s : Stage A E a b rev z x) (ab : a < b) :
    A.clock6 z ∈ Icc (0 : Fin 6 → ℝ) (fun _ => 3) ∧
    x ∈ Icc (fun _ => a-1) (fun _ => b+1) := by
  have bound (i : Fin 6) : A.clock6 z i ∈ Icc (0:ℝ) 3 := by
    unfold ScaleArray.clock6 timesOf Split.orderedTimes
    exact ScaleArray.six_bounds (A.test m 0 k).ht _ _ _ _ _ _
  refine ⟨⟨fun i => (bound i).1,fun i => (bound i).2⟩,?_⟩
  have ord := s.lifts.2.1
  cases rev <;> simp only [initialTime,finalTime,Bool.false_eq_true,↓reduceIte,Arc.Across] at ord
  all_goals
    rcases ord with h|h
    all_goals
      constructor <;> intro j <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;>
        linarith only [ab,h]

theorem FarRows.sequence (rows : FarRows A E a b) (no : ¬ HasTrefoilHexagon K) (ab : a < b) :
    ∃ (m k : ℕ → ℕ) (rev : Bool) (z : ∀ i, (A.test (m i) 0 (k i)).S)
      (x : ℕ → Fin 4 → ℝ) (q : Fin 6 → ℝ) (y : Fin 4 → ℝ),
      StrictMono m ∧ (∀ i, Stage A E a b rev (z i) (x i)) ∧
      Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q) ∧ Tendsto x atTop (𝓝 y) ∧ q 4 < q 5 := by
  obtain ⟨ε,he,late⟩ := A.blue_margin
  obtain ⟨N,tail⟩ := eventually_atTop.mp (rows.stages no late)
  let j (i : ℕ) := N+i
  have hj : StrictMono j := fun _ _ lt => Nat.add_lt_add_left lt N
  choose k d z x stage using fun i => tail (j i) (Nat.le_add_right _ _)
  obtain ⟨φ,rev,mono,eq⟩ := fixed_direction d
  have fixed (i) : Stage A E a b rev (z (φ i)) (x (φ i)) := by
    rw [← eq i]; exact (stage _).1
  let F (i) := (A.clock6 (z (φ i)),x (φ i))
  obtain ⟨⟨q,y⟩,_,ψ,mon,cv⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := F) (fun i => (fixed i).bounds ab)
  have gap : ε ≤ q 5 - q 4 := by
    apply ge_of_tendsto' ((tendsto_pi_nhds.mp cv.fst_nhds 5).sub (tendsto_pi_nhds.mp cv.fst_nhds 4))
    exact fun i => (stage _).2
  exact ⟨j ∘ φ ∘ ψ,k ∘ φ ∘ ψ,rev,fun i => z (φ (ψ i)),x ∘ φ ∘ ψ,q,y,
    hj.comp (mono.comp mon),fun i => fixed (ψ i),cv.fst_nhds,cv.snd_nhds,sub_pos.mp (he.trans_le gap)⟩

end
end Tame.Ray.Box.Common

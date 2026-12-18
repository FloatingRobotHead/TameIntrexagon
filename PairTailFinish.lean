module

public import PairTailOrder
public import ApproachUsable
public import JExit

@[expose] public section

/-! Paired records with a common limiting frame and a common sign.
The fixed dyadic gap is retained through the last extraction. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ}

set_option maxHeartbeats 1200000 in
theorem RowLifts.finish (h : RowLifts A E m rev z P v) (mix : MixedEnds A E rev)
    (rate : A.Reciprocal) (straight : ScaleArray.Sweep.Straight (A.p m) rev (A.μ m) z P)
    : HasTrefoilHexagon K := by
  by_contra no
  classical
  let color (n : ℕ) : Bool := decide (Access K E (-1) (z n).V)
  have cmp : IsCompact (Icc (0 : Fin 6 → ℝ) (fun _ => 2)) := isCompact_Icc
  have mem : ∀ᶠ n in atTop, v n ∈ Icc (0 : Fin 6 → ℝ) (fun _ => 2) :=
    Eventually.of_forall fun n =>
      ⟨fun j => ((h.data n).bounds j).1,fun j => ((h.data n).bounds j).2⟩
  obtain ⟨δ,hd,gap⟩ := h.uniform_gap straight
  obtain ⟨i,k,a,g,d,D,j,sp,labels,close,_,V,T,hV,hT,cv,ct,_,cx⟩ :=
    straight_records rate color h.fixed straight v cmp mem (half_pos (lt_min hd zero_lt_one))
  obtain ⟨r,off,line⟩ := straight k sp.second
  obtain ⟨ψ,u,c⟩ := h.coherent r
  obtain ⟨hl,hx,det⟩ := label_frame r c.fixed off line (D := D) (j := j)
    (fun n => (labels n).2)
  let φ := r.φ ∘ ψ
  have mono : StrictMono φ := r.mono.comp c.mono
  have ord := h.cross_order (i := i ∘ φ) (k := k ∘ φ) hd gap
    (sp.first.comp mono) c.cv (mono.tendsto_atTop.eventually close)
  let b (n : ℕ) := v (i (φ n)) 4
  have cross : ∀ᶠ n in atTop, E.H (K.curve (b n)) = E.d ∧
      (Access K E (-1) (z (k (φ n))).V ∨ Access K E 1 (K.curve (b n))) ∧
      (if rev then u 3 < b n ∧ b n < u 5 else u 5 < b n ∧ b n < u 3) := by
    filter_upwards [ord] with n ho
    refine ⟨?_,?_,ho⟩
    · rw [show K.curve (b n) = _ from h.g (i (φ n))]
      have plane := (h.on (i (φ n))).2
      rw [E.plane] at plane
      exact plane
    rw [show K.curve (b n) = _ from h.g (i (φ n))]
    rcases h.danger (i (φ n)) with neg|pos
    · left
      have eq := (sp.label (φ n)).2.trans (sp.label (φ n)).1.symm
      exact of_decide_eq_true (eq.trans (decide_eq_true neg))
    exact Or.inr pos
  have usable := c.usable (b := b) mix no hl hx det (c.eventually_outside mix no off) cross
  have eq : along D (K.curve (u 1)-P) = V := by
    have ct' := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)
    have cl := ((along D).continuous_of_finiteDimensional.tendsto _).comp (ct'.sub_const P)
    exact tendsto_nhds_unique cl ((cv.comp mono.tendsto_atTop).congr fun n =>
      congrArg (fun Y => along D (Y-P)) (c.q n).symm)
  have eq' : (fun n => K.curve (b n)) = fun n => (z (i (φ n))).G :=
    funext fun n => h.g _
  rw [eq,eq'] at usable
  exact no <| paired_exit (z := z) (m := m) (P := P) (l := along D) (x := across D j)
    mix (sp.subseq mono) hV hT (cv.comp mono.tendsto_atTop) (ct.comp mono.tendsto_atTop)
    (cx.comp mono.tendsto_atTop) usable

end
end Tame.Ray.Box.Mixed.Sweep

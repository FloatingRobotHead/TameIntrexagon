module

public import SweepNoCross
public import SweepAlternating
public import SweepThresholdOrder
public import SweepContradiction
public import SweepTripleRaw

@[expose] public section

/-!
# Ordered triples from the original component, at every middle scale

The outer parameters and the positive endpoint stay fixed. The innermost
tests can be taken beyond an arbitrary prescribed cutoff, varying with n.
The model is used only for the limiting estimates. All six curve times
and all contact signs belong to the unmodified knot.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

namespace Sweep

structure Sample (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (p z : (A.test m n k).S) : Prop where
  pair : Alternating A E rev t y p z
  single : A.SoloRecord E rev z
  accurate : ScaleArray.Sweep.accurate A m n k
  separated : (A.R 0).σ / 2 ≤ dist (point K rev t) (A.hitPoint (!rev) z) ∧
    (A.R 0).σ / 2 ≤ dist (A.hitPoint (!rev) z) (A.hitPoint rev z) ∧
    (A.R 0).σ ≤ dist (point K rev t) (A.hitPoint rev z)
  timestamps : ∃ u : Fin 6 → ℝ,
    (if rev then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1) ∧
    K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
    K.curve (u 1) = A.hitPoint (!rev) z ∧
    K.curve (u 2) = ((A.test m n k).base z).val (if rev then 2 else 3) ∧
    K.curve (u 3) = ((A.test m n k).base z).val (if rev then 3 else 2) ∧
    K.curve (u 4) = A.hitPoint rev z ∧
    K.curve (u 5) = point K rev t ∧
    ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J ∧
      ¬ Crossing (K.curve (u 0)) (K.curve (u 1)) (K.curve f) (K.curve (u 4)) (K.curve (u 5))

def Samples (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (m : ℕ) : Prop :=
  ∀ n, ∀ᶠ k in atTop, ∃ p z : (A.test m n k).S, Sample A E rev t y p z

def Diagonals (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (m : ℕ) : Prop :=
  ∀ cutoff : ℕ → ℕ, ∃ k : ℕ → ℕ, ∃ p z : ∀ n, (A.test m n (k n)).S,
    (∀ n, cutoff n ≤ k n ∧ Sample A E rev t y (p n) (z n)) ∧
    Nonempty (ScaleArray.Sweep.Limit (A.p m) rev (A.μ m)
      (fun n => ScaleArray.Sweep.reading A rev (p n) (z n)))

end Sweep
open Sweep

theorem Persistent.samples (h : Persistent A E rev x y s t)
    (seam : A.Seamed) (splice : A.Spliced) (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, Samples A E rev t y m := by
  filter_upwards [A.ready,h.alternating seam splice no,A.sweep_separation] with m ready pairs sep n
  filter_upwards [pairs n,h.mixed.alternating_solo no ready splice n,
    ScaleArray.Sweep.row_accurate A m n,sep n] with k pair only acc dis
  obtain ⟨p,z,a⟩ := pair
  obtain ⟨left,right,_⟩ := a.strict
  have far := dis p z rev a.base left right
  rw [a.fixed] at far
  exact ⟨p,z,a,only t y p z a,acc,far,a.no_cross h no⟩

theorem Persistent.diagonals (h : Persistent A E rev x y s t)
    (seam : A.Seamed) (splice : A.Spliced) (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, Samples A E rev t y m ∧ Diagonals A E rev t y m := by
  filter_upwards [h.samples seam splice no,ScaleArray.Sweep.diagonal_limit A rev]
      with m samples lim
  refine ⟨samples,?_⟩
  intro cutoff
  have pick (n : ℕ) : ∃ k, ∃ p z : (A.test m n k).S,
      cutoff n ≤ k ∧ Sample A E rev t y p z := by
    obtain ⟨k,low,p,z,a⟩ := ((eventually_ge_atTop (cutoff n)).and (samples n)).exists
    exact ⟨k,p,z,low,a⟩
  choose k p z sig using pick
  refine ⟨k,p,z,sig,lim k p z ?_⟩
  intro n
  have a := (sig n).2.pair
  exact ⟨(sig n).2.accurate,a.base,a.station,a.before,a.after⟩

end
end Tame.Ray.Box.Mixed

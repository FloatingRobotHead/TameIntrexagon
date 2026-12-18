module

public import Tame.BoxGaps
public import Tame.ContinuousChange

@[expose] public section

/-!
# Two model rays on the augmented annulus

The box width w controls the two time gaps. It is independent of the
denominator cutoff c and the displacement cutoff η. The two perturbations
can depend on the entire base and on the station.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

variable {τ w : ℝ}

def offset (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (i : Bool) : Time :=
  ⟨gap w x i, hw.le.trans (gap_mem hw' x i).1,
    (gap_mem hw' x i).2.trans (sub_le_self _ hw.le)⟩

theorem offset_pos (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (i : Bool) :
    0 < (offset hw hw' x i).val := hw.trans_le (gap_mem hw' x i).1

def tip (K : Knot) (z : Base τ) (j : Time) :=
  K.curve (z.1.val + z.2.val + j.val)

def leanU (κ : Time) (i : Bool) := if i then κ.val else 1-κ.val
def side (i : Bool) : ℝ := if i then -1 else 1

abbrev Errors (τ : ℝ) := Bool → FrameBase τ → ℝ → Point

def pair (K : Knot) (hw : 0 < w) (hw' : w < 1/2)
    (c η p μ : ℝ) (κ : Time) (E : Errors τ) (i : Bool) (x : FrameBase τ) (r : ℝ) :=
  change c η (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (tip K x.1 (offset hw hw' x true)) (direction K x.1)
    (leanU κ i) (side i) r p μ (E i x r)

variable (K : Knot) {c η : ℝ} (hw : 0 < w) (hw' : w < 1/2)
    (p μ : ℝ) (κ : Time) (E : Errors τ)

theorem pair_cont (ht : 0 < τ) (hc : 0 < c) (η : ℝ)
    (ce : ∀ i, Continuous (E i).uncurry) (i : Bool) :
    Continuous (pair K hw hw' c η p μ κ E i).uncurry := by
  have a : Continuous (fun x : FrameBase τ => first K x.1) :=
    K.continuous.comp continuous_fst.fst.subtype_val
  have u : Continuous (fun x : FrameBase τ => travel K (x.1,offset hw hw' x false)) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add (gap_continuous w false))
  have b : Continuous (fun x : FrameBase τ => second K x.1) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val)
  have z : Continuous (fun x : FrameBase τ => tip K x.1 (offset hw hw' x true)) :=
    K.continuous.comp ((continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val).add
      (gap_continuous w true))
  have d : Continuous (fun x : FrameBase τ => direction K x.1) :=
    ((b.sub a).norm.inv₀ fun x => norm_ne_zero_iff.mpr (secant_nonzero K ht x.1)).smul (b.sub a)
  exact change_cont hc η (a.comp continuous_fst) (u.comp continuous_fst)
    (b.comp continuous_fst) (z.comp continuous_fst) (d.comp continuous_fst)
    continuous_const continuous_const continuous_snd continuous_const continuous_const (ce i)

theorem pair_periodic (c η : ℝ) (se : ∀ i d u, E i (topEdge d,u) = E i (bottom d,u))
    (i : Bool) (d : Icc τ (1-τ)) (u : Bool → Time) :
    pair K hw hw' c η p μ κ E i (topEdge d,u) =
      pair K hw hw' c η p μ κ E i (bottom d,u) := by
  have a : first K (topEdge d) = first K (bottom d) := by
    simpa [first,topEdge,bottom] using K.periodic 0
  have b : second K (topEdge d) = second K (bottom d) := by
    simpa [second,topEdge,bottom,add_comm] using K.periodic d.val
  have dir : direction K (topEdge d) = direction K (bottom d) := by
    rw [direction,direction,a,b]
  have next (j : Bool) :
      K.curve (start (topEdge d,u) j + gap w (topEdge d,u) j) =
      K.curve (start (bottom d,u) j + gap w (bottom d,u) j) := by
    rw [start_seam,add_right_comm,K.periodic]
    rfl
  have red : travel K (topEdge d,offset hw hw' (topEdge d,u) false) =
      travel K (bottom d,offset hw hw' (bottom d,u) false) := next false
  have blue : tip K (topEdge d) (offset hw hw' (topEdge d,u) true) =
      tip K (bottom d) (offset hw hw' (bottom d,u) true) := next true
  funext r
  simp only [pair,a,b,dir,red,blue,se]

theorem pair_close (c : ℝ) (he : 0 < η) (i : Bool) (x : FrameBase τ) (r : ℝ) :
    dist (pair K hw hw' c (η/2) p μ κ E i x r) (secant K x.1 r) ≤ η := by
  unfold pair secant
  exact (close (half_pos he) _ _ _ _ _ _ _ _ _ _ _).trans (by linarith)

theorem anchor_wz (x : FrameBase τ) :
    K.curve (wz K hw hw' x).1 = second K x.1 :=
  knot_fract K (x.1.1.val + x.1.2.val)

end
end Tame.Ray.Split

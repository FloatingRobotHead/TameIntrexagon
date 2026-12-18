module

public import SweepTripleAlgebra
public import Tame.ContinuousChange

@[expose] public section

/-!
# Uniform approximation of each perturbed ray

At fixed positive μ the spatial error can be made as small as desired by
closing the front pair and shrinking the model-coordinate errors. The
estimate is uniform over the six clocks and the full raw station interval.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split Lift
noncomputable section

abbrev Clock := Fin 6 → ℝ

def longitudinal (A W Z : Space) (p : ℝ) := (1-p) • W + p • Z - A
def transverse (W Z : Space) (b : Bool) := if b then Z-W else -(Z-W)

def stationFactor (c : ℝ) (A W : Space) (r : ℝ) := 1 + r / max c ‖W-A‖

def ideal (A W Z : Space) (b : Bool) (p μ s : ℝ) :=
  outer A (longitudinal A W Z p) (transverse W Z b) μ s

theorem ideal_other (A W Z : Space) (b : Bool) (p μ s : ℝ) :
    ideal A W Z (!b) p μ s =
      innerHit A (longitudinal A W Z p) (transverse W Z b) μ s := by
  cases b <;> simp [ideal,outer,innerHit,transverse,sub_eq_add_neg]

variable (K : Knot) (c p μ κ : ℝ) (b : Bool)

def finiteHit (t : Clock) (r : ℝ) (e : Model.Point) :=
  Split.sample c (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 3)) (K.curve (t 4))
    (if b then κ else 1-κ) (if b then -1 else 1) r p μ e

def limitingHit (t : Clock) (r : ℝ) :=
  ideal (K.curve (t 0)) (K.curve (t 3)) (K.curve (t 4)) b p μ
    (stationFactor c (K.curve (t 0)) (K.curve (t 3)) r)

theorem collapsed {t : Clock} (r : ℝ) (eq : t 1 = t 0) :
    finiteHit K c p μ κ b t r 0 = limitingHit K c p μ b t r := by
  have same (A W : Space) (k : ℝ) : vector A A W k = W-A := by
    unfold vector
    rw [← add_smul,sub_add_cancel,one_smul]
  unfold finiteHit limitingHit ideal outer Split.sample longitudinal stationFactor
  rw [eq,add_zero,frameMap_apply]
  cases b <;> simp only [model,station,same,transverse,Bool.false_eq_true,↓reduceIte] <;> module

theorem finite_cont (hc : 0 < c) :
    Continuous (fun z : (Clock × ℝ) × Model.Point => finiteHit K c p μ κ b z.1.1 z.1.2 z.2) := by
  have C (j : Fin 6) : Continuous (fun z : (Clock × ℝ) × Model.Point => K.curve (z.1.1 j)) :=
    K.continuous.comp ((continuous_apply j).comp continuous_fst.fst)
  exact sample_cont hc (C 0) (C 1) (C 3) (C 4) continuous_const continuous_const
    continuous_fst.snd continuous_const continuous_const continuous_snd

theorem limiting_cont (hc : 0 < c) :
    Continuous (fun z : Clock × ℝ => limitingHit K c p μ b z.1 z.2) := by
  have C (j : Fin 6) : Continuous (fun z : Clock × ℝ => K.curve (z.1 j)) :=
    K.continuous.comp ((continuous_apply j).comp continuous_fst)
  have s : Continuous (fun z : Clock × ℝ =>
      stationFactor c (K.curve (z.1 0)) (K.curve (z.1 3)) z.2) :=
    continuous_const.add (continuous_snd.div (continuous_const.max ((C 3).sub (C 0)).norm)
      (fun _ => (hc.trans_le (le_max_left _ _)).ne'))
  have lat := ((continuous_const (y := μ)).mul s).sub
    (((continuous_const (y := μ)).mul (s.sub (continuous_const (y := 1)))).div_const 4)
  have T : Continuous (fun z : Clock × ℝ =>
      transverse (K.curve (z.1 3)) (K.curve (z.1 4)) b) := by
    cases b
    · exact ((C 4).sub (C 3)).neg
    · exact (C 4).sub (C 3)
  exact ((C 0).add (s.smul ((((C 3).const_smul (1-p)).add ((C 4).const_smul p)).sub
    (C 0)))).sub (lat.smul T)

end
end Tame.Ray.Box.ScaleArray.Sweep

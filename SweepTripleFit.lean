module

public import SweepTripleUniform
public import SweepTripleLimits
public import Tame.SixTimes

@[expose] public section

/-!
# Taking three contacts on the original curve

The three witnesses may have different clocks, stations and errors. Only
their four spatial vertices must agree. In particular no choice of a lift
of the circular parameter is required at the seam.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Split Lift
noncomputable section

def frame (K : Knot) (t : Clock) := fun j : Fin 4 => K.curve (t (frameIndex j))

def hit (K : Knot) (t : Clock) (b : Bool) := K.curve (t (if b then 5 else 2))

def fitted (K : Knot) (c p μ κ : ℝ) (t : Clock) (r : Bool → ℝ) (e : Bool → Model.Point) : Prop :=
  let A := K.curve (t 0)
  let U := K.curve (t 1)
  let W := K.curve (t 3)
  let s := station c A U W (1-κ) (r false)
  let d := station c A U W κ (r true)
  Fit K t p s d (Model.V μ κ s + e false) (Model.D μ κ d + e true)

variable {K : Knot} {c p μ κ : ℝ} {t : Clock} {r : Bool → ℝ} {e : Bool → Model.Point}

theorem fitted.hit_eq (h : fitted K c p μ κ t r e) (b : Bool) :
    hit K t b = finiteHit K c p μ κ b t (r b) (e b) := by
  unfold fitted at h
  cases b
  · simp only [finiteHit,Split.sample,Bool.false_eq_true,↓reduceIte,model_red]
    exact h.red.symm
  · simp only [finiteHit,Split.sample,↓reduceIte,model_blue]
    exact h.blue.symm

def reference (c p μ : ℝ) (B : Fin 4 → Space) (b : Bool) (r : ℝ) :=
  ideal (B 0) (B 2) (B 3) b p μ (stationFactor c (B 0) (B 2) r)

def close (K : Knot) (c p μ : ℝ) (t : Clock) (b : Bool) (r : ℝ) : Prop :=
  ‖hit K t b - reference c p μ (frame K t) b r‖ ≤ μ^2

/-- This single tolerance works for all actual contacts and both colors. -/
theorem uniform_fit (K : Knot) (c p μ κ R : ℝ) (hc : 0 < c) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : Clock) (fun _ => 3), ∀ r e,
      fitted K c p μ κ t r e → |t 1 - t 0| < δ →
        ∀ b, r b ∈ Icc 0 R → ‖e b‖ < δ → close K c p μ t b (r b) := by
  obtain ⟨d,hd,red⟩ := uniform K c p μ κ R false hc (sq_pos_of_pos hμ)
  obtain ⟨f,hf,blue⟩ := uniform K c p μ κ R true hc (sq_pos_of_pos hμ)
  refine ⟨min d f,lt_min hd hf,?_⟩
  intro u bu s w h gap b mem err
  unfold close
  rw [h.hit_eq]
  cases b
  · exact red u bu _ mem _ (lt_min_iff.mp gap).1 (lt_min_iff.mp err).1
  · exact blue u bu _ mem _ (lt_min_iff.mp gap).2 (lt_min_iff.mp err).2

/-- An alternating triple uses a common longitudinal direction, transverse
axis and denominator, including when the outer contacts are red. -/
theorem common_frame {u w : Clock} {b : Bool} {a v g : ℝ}
    (P : close K c p μ t b a) (V : close K c p μ u (!b) v) (G : close K c p μ w b g)
    (uv : frame K u = frame K t) (wv : frame K w = frame K t) :
    let B := frame K t
    Approximates (B 0) (longitudinal (B 0) (B 2) (B 3) p) (transverse (B 2) (B 3) b)
      (hit K t b) (hit K u (!b)) (hit K w b) μ (stationFactor c (B 0) (B 2) a)
      (stationFactor c (B 0) (B 2) v) (stationFactor c (B 0) (B 2) g) := by
  unfold close at V G
  rw [uv] at V
  rw [wv] at G
  unfold reference at V
  rw [ideal_other] at V
  exact ⟨P,V,G⟩

end
end Tame.Ray.Box.ScaleArray.Sweep

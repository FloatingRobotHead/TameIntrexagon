module

public import TubeShear

@[expose] public section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

variable {n : ℕ} [NeZero n] {v : Fin n → Space}

/-- A constant first transverse axis and a mitered second one.
The sign condition says that the outgoing and incoming edges
cross the shared transverse plane in the same direction. -/
structure Framing (v : Fin n → Space) where
  u : Space
  w : Fin n → Space
  a : Fin n → ℝ
  b : Fin n → ℝ
  e : Fin n → R3 ≃ₗ[ℝ] Space
  coords : ∀ i (s y z : ℝ), e i (s,y,z) =
    s • (v (i+1) - v i) + y • w i + z • u
  step : ∀ i, w (i+1) = w i + a i • (v (i+1) - v i) + b i • u
  sign : ∀ i, 0 < ((e (i+1)).symm (v (i+1) - v i)).1

namespace Framing
variable (D : Framing v)

def chart (i : Fin n) : R3 ≃ₜ Space :=
  ((bend (D.a i) (D.b i)).trans (D.e i).toContinuousLinearEquiv.toHomeomorph).trans
    (Homeomorph.addLeft (v i))

def Small (p : Plane) : Prop :=
  |p.1| ≤ 1/8 ∧ ∀ i, |2 * D.a i * p.1| ≤ 1/8

theorem near_small : ∀ᶠ p in 𝓝 (0 : Plane), D.Small p := by
  apply Filter.Eventually.and
  · exact (continuous_fst.abs.continuousAt.eventually
      (ge_mem_nhds (by norm_num : |(0:Plane).1| < 1/8)))
  · apply eventually_all.mpr
    intro i
    exact ((continuous_const.mul continuous_fst).abs.continuousAt.eventually
      (ge_mem_nhds (by norm_num : |2 * D.a i * (0:Plane).1| < 1/8)))

theorem center (i : Fin n) (s : ℝ) : D.chart i (s,0) = edge (v i) (v (i+1)) s := by
  change v i + D.e i (bend _ _ (s,0)) = _
  rw [bend_zero]
  change v i + D.e i (s,0,0) = _
  rw [D.coords, edge]
  module

theorem left {p : Plane} (h : D.Small p) (i : Fin n) {s : ℝ} (hs : s ≤ 1/4) :
    D.chart i (s,p) = v i + D.e i (s,p) := by
  change v i + D.e i (bend (D.a i) (D.b i) (s,p.1,p.2)) = _
  rw [bend_left hs h.1 (h.2 i)]

theorem right {p : Plane} (h : D.Small p) (i : Fin n) {s : ℝ} (hs : 3/4 ≤ s) :
    D.chart i (s,p) = v (i+1) + D.e (i+1) (0,p) + (s-1) • (v (i+1) - v i) := by
  change v i + D.e i (bend (D.a i) (D.b i) (s,p.1,p.2)) =
    v (i+1) + D.e (i+1) (0,p.1,p.2) + _
  rw [bend_right hs h.1 (h.2 i),D.coords,D.coords,D.step]
  module

theorem seam {p : Plane} (h : D.Small p) (i : Fin n) :
    D.chart i (1,p) = D.chart (i+1) (0,p) := by
  rw [D.right h i (by norm_num),D.left h (i+1) (by norm_num)]
  simp

def side (i : Fin n) (x : Space) : ℝ := ((D.e i).symm (x - v i)).1

theorem outgoing {p : Plane} (h : D.Small p) (i : Fin n) {s : ℝ} (hs : s ≤ 1/4) :
    D.side i (D.chart i (s,p)) = s := by
  simp [side, D.left h i hs]

theorem incoming {p : Plane} (h : D.Small p) (i : Fin n) {s : ℝ} (hs : 3/4 ≤ s) :
    D.side (i+1) (D.chart i (s,p)) = (s-1) * ((D.e (i+1)).symm (v (i+1) - v i)).1 := by
  rw [side,D.right h i hs,add_assoc,add_sub_cancel_left,map_add,map_smul,
    LinearEquiv.symm_apply_apply]
  simp

theorem separate {p q : Plane} (hp : D.Small p) (hq : D.Small q) (i : Fin n)
    {s t : ℝ} (hs : 3/4 ≤ s) (ht : t ≤ 1/4) (ls : s < 1) (lt : 0 ≤ t) :
    D.chart i (s,p) ≠ D.chart (i+1) (t,q) := by
  intro eq
  have e := congrArg (D.side (i+1)) eq
  rw [D.incoming hp i hs,D.outgoing hq _ ht] at e
  exact (not_lt.mpr lt) (e ▸ mul_neg_of_neg_of_pos (sub_neg.mpr ls) (D.sign i))

theorem chart_rule (i : Fin n) (L : Space →ₗ[ℝ] ℝ) :
    Rule (fun p => L (D.chart i p)) := by
  have h := (Rule.const (L (v i))).add
      ((((Rule.adj_rule (D.a i)).mul (L (v (i+1) - v i))).add
        (Rule.y.mul (L (D.w i)))).add ((Rule.tilt_rule (D.b i)).mul (L D.u)))
  convert h using 1
  funext p
  change L (v i + D.e i (adj _ _ _,p.2.1, p.2.2 + D.b i * tilt _ _)) = _
  rw [map_add,D.coords,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring
end Framing

end
end Tame.Tubular

module

public import SweepThresholdCoherent
public import SweepFlatAnchor
public import SweepTripleLabels

@[expose] public section

/-! On a transverse limiting frame every point of the first section
sufficiently near the limiting anchor is on the same line through P. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.flat (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p}) :
    ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I →
      K.curve e - P ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p} := by
  let U := longitudinal r.A r.W r.Z p
  let T := transverse r.W r.Z rev
  let D := unitAxis U
  have hl : 0 < along D U := (along_axis r.nonzero).trans_gt (norm_pos_iff.mpr r.nonzero)
  have give (x : Space →ₗ[ℝ] ℝ) (ax : x U = 0) (pos : 0 < x T) :
      ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) = 0 := by
    have det : 0 < area (along D) x U T := by
      rw [area,ax,zero_mul,sub_zero]
      exact mul_pos hl pos
    exact flat_anchor mix no r c.hp c.hs c.fixed c.planeP c.on c.anchors c.pos c.danger
      c.mono c.cv c.ord c.a c.q c.g c.t c.rear.band c.rear.rear c.rear.tip
      (c.behind hl ax det) hl ax det
  obtain ⟨j,_,pos⟩ := index_limit (w := fun _ => T) tendsto_const_nhds off
  have all (i : Fin 3) :
      ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → across D (i,true) (K.curve e-P) = 0 := by
    let x := across D (i,true)
    have ax : x U = 0 := across_axis r.nonzero _
    rcases lt_trichotomy (x T) 0 with neg|zero|positive
    · simpa only [LinearMap.neg_apply,neg_eq_zero] using
        give (-x) (by rw [LinearMap.neg_apply,ax,neg_zero]) (neg_pos.mpr neg)
    · have ay : across D j U = 0 := across_axis r.nonzero _
      have sum := give (x + across D j) (by rw [LinearMap.add_apply,ax,ay,zero_add])
        (by rw [LinearMap.add_apply,zero,zero_add]; exact pos)
      filter_upwards [sum, give (across D j) ay pos] with e h k hi
      have equal := h hi
      rw [LinearMap.add_apply,k hi,add_zero] at equal
      exact equal
    exact give x ax positive
  filter_upwards [eventually_all.mpr all] with e h hi
  have eq : K.curve e - P = (along D (K.curve e - P)) • D := by
    ext i
    have hz := h i hi
    change (K.curve e - P) i - D i * along D (K.curve e - P) = 0 at hz
    change (K.curve e - P) i = along D (K.curve e - P) * D i
    linarith only [hz]
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))

theorem Coherent.flat_subsequence (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p}) :
    ∀ᶠ i in atTop, P - (z (r.φ (ψ i))).A ∈
      Submodule.span ℝ {longitudinal r.A r.W r.Z p} := by
  filter_upwards [(tendsto_pi_nhds.mp c.cv 0).eventually (c.flat mix no off)] with i hi
  rw [← c.a i,← neg_sub]
  exact Submodule.neg_mem _ (hi (by rw [c.a]; exact c.anchors _))

end
end Tame.Ray.Box.Mixed.Sweep

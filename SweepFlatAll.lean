module

public import SweepFlatSample

@[expose] public section

/-! The conclusion near the anchor depends only on the position of a
point of the knot. Hence it holds along the entire extracted sequence,
even though the time lifts were chosen on a further subsequence. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem spatial_near {t : ℝ} {g : Space → Prop} (h : ∀ᶠ a in 𝓝 t, g (K.curve a)) :
    ∀ᶠ X in 𝓝 (K.curve t), X ∈ range K.curve → g X := by
  obtain ⟨ε,he,good⟩ := Metric.eventually_nhds_iff.mp h
  let a := t - 1/2
  let bad := Icc a (a+1) ∩ (Metric.ball t ε)ᶜ
  have cc : IsCompact (K.curve '' bad) :=
    (isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl).image K.continuous
  have outside : K.curve t ∉ K.curve '' bad := by
    rintro ⟨x,⟨⟨l,r⟩,far⟩,eq⟩
    unfold a at l r
    rcases lt_trichotomy x t with lt|e|gt
    · exact knot_distinct K lt (by linarith) eq
    · exact far (e.symm ▸ Metric.mem_ball_self he)
    · exact knot_distinct K gt (by linarith) eq.symm
  filter_upwards [cc.isClosed.isOpen_compl.eventually_mem outside] with Y safe hy
  obtain ⟨b,rfl⟩ := hy
  let x := a + Int.fract (b-a)
  have hx : x ∈ Icc a (a+1) :=
    ⟨le_add_of_nonneg_right (Int.fract_nonneg _),add_lt_add_right (Int.fract_lt_one _) a |>.le⟩
  have eq : K.curve x = K.curve b := by
    rw [show x = b - (⌊b-a⌋:ℝ) by unfold x Int.fract; ring]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := b) ⌊b-a⌋
  rw [← eq]
  exact good (by_contra (fun hn => safe ⟨x,⟨hx,hn⟩,eq⟩))

theorem Coherent.flat_all (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p}) :
    ∀ᶠ i in atTop, P - (z (r.φ i)).A ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p} := by
  have ea : K.curve (u 0) = r.A := tendsto_nhds_unique
    ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 0))
    ((r.ca.comp c.mono.tendsto_atTop).congr (fun i => (c.a i).symm))
  have local_line := spatial_near (K := K) (t := u 0)
    (g := fun X => X ∈ A.I → X - P ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    (c.flat mix no off)
  rw [ea] at local_line
  filter_upwards [r.ca.eventually local_line] with i hi
  have mem := c.anchors (r.φ i)
  have range_mem : (z (r.φ i)).A ∈ range K.curve := by
    obtain ⟨_,_,_,eq,_⟩ := A.pin.left
    rw [eq] at mem
    exact (connectedComponentIn_subset _ _ mem).1
  rw [← neg_sub]
  exact Submodule.neg_mem _ (hi range_mem mem)

end
end Tame.Ray.Box.Mixed.Sweep

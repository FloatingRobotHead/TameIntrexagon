module

public import FlatLimitOrder

@[expose] public section

/-!
# Two-sided anchors and a rear crossing at a collinear diagonal

The sole extra choice is the countable exclusion list made before the
array is extracted. No geometric regularity of the knot is assumed.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {f : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem Coherent.flat_bracket_of (c : Coherent A E rev P r ψ v u)
    (h : FlatGeometry A P (longitudinal r.A r.W r.Z p) u f l D X) :
    ∃ w g ep en, FlatBracket A P u w g ep en l D X := by
  let U := longitudinal r.A r.W r.Z p
  have fix : P = r.A + r.a • U := r.fixed_position c.fixed
  have ct (i) : Tendsto (fun n => K.curve (v n i)) atTop (𝓝 (K.curve (u i))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv i)
  have ca : K.curve (u 0) = r.A := tendsto_nhds_unique (ct 0)
    ((r.ca.comp c.mono.tendsto_atTop).congr (fun i => (c.a i).symm))
  have cv : K.curve (u 1) = r.A + r.v • U := tendsto_nhds_unique (ct 1)
    ((r.tracks.middle_hit.comp c.mono.tendsto_atTop).congr (fun i => (c.q i).symm))
  have cg : K.curve (u 4) = r.A + r.g • U := tendsto_nhds_unique (ct 4)
    ((r.tracks.last_hit.comp c.mono.tendsto_atTop).congr (fun i => (c.g i).symm))
  have cp : K.curve (u 5) = P := tendsto_nhds_unique (ct 5)
    (tendsto_const_nhds.congr fun i => (c.t i).symm)
  have coord (a : ℝ) : D (r.A + a • U - P) = a-r.a ∧ X (r.A + a • U - P) = 0 := by
    rw [fix,add_sub_add_left_eq_sub]
    simp only [map_sub,map_smul,smul_eq_mul,show D U = 1 from h.norm,
      show X U = 0 from h.lateral,mul_one,mul_zero,sub_zero,and_self]
  have low : D (K.curve (u 0)-P) < 0 := by
    rw [ca]
    have a := (coord 0).1
    rw [zero_smul,add_zero] at a
    linarith only [a,r.order.1]
  have va : 0 < D (K.curve (u 1)-P) := by
    rw [cv,(coord _).1]
    exact sub_pos.mpr r.order.2.1
  have vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P) := by
    rw [cv,cg,(coord _).1,(coord _).1]
    exact sub_lt_sub_right r.order.2.2 _
  have left : K.curve (u 0) ≠ K.curve (u 1) := fun e => (low.trans va).ne (by rw [e])
  have right : K.curve (u 4) ≠ K.curve (u 5) := by
    intro e
    exact (va.trans vb).ne (by rw [e,cp,sub_self,map_zero])
  have edge : K.curve (u 0) ≠ K.curve (u 5) := by
    intro e
    exact low.ne (by rw [e,cp,sub_self,map_zero])
  exact h.bracket (c.flat_order h.lift left right edge) cp (by rw [cv]; exact (coord _).2)
    (by rw [cg]; exact (coord _).2) va vb

theorem Coherent.flat_bracket {x y s t : ℝ} {m : ℕ} {k : ℕ → ℕ}
    {p z : ∀ n, (A.test m n (k n)).S}
    {r : Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n))}
    (c : Coherent A E rev (point K rev t) r ψ v u) (h : Persistent A E rev x y s t)
    (inc : FlatLimit.exclusions K ⊆ L)
    (flat : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}) :
    ∃ w g ep en l D X, FlatBracket A (point K rev t) u w g ep en l D X := by
  obtain ⟨_,l,eq,away,good⟩ := r.flat_line flat
  obtain ⟨oi,oj⟩ := h.arm.outside t ⟨h.interior.1.trans_le h.interior.2.1,h.interior.2.2⟩
  obtain ⟨f,D,X,b⟩ := c.flat_geometry h.mem_endpoints oi oj flat eq (fun a => away (inc a)) good
  obtain ⟨w,g,ep,en,test⟩ := c.flat_bracket_of b
  exact ⟨w,g,ep,en,l,D,X,test⟩

end
end Tame.Ray.Box.Mixed.Sweep

module

public import PlanarPentagon

@[expose] public section

/-!
# Quantitative planar markers

Write E,Q,F,G,T in the order used by the pentagon test. A transverse
coordinate vanishing on ET has absolute ratio |x(Q)| / |x(F)| equal
to l*w/z. The bound l*w < B*z is an open coefficient condition and
does not divide by either of the two transverse distances.
-/
namespace Tame.Triangle
open Set Filter Topology
noncomputable section
variable {E Q F G T M : Space} {H X : Space →ₗ[ℝ] ℝ} {s B : ℝ}

theorem Marker.transverse (m : Marker E Q F G T) (xt : X (T-E) = 0) :
    m.z * X (G-E) = -(m.w * X (F-E)) ∧ X (Q-E) = m.l * X (G-E) := by
  have tip : m.z * X (G-E) + m.w * X (F-E) = 0 := by
    rw [m.tip] at xt
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at xt ⊢
    linear_combination xt - X E * m.sumd
  have cross : m.z/(m.z+m.w) * X (G-E) + m.w/(m.z+m.w) * X (F-E) = 0 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,tip,zero_div]
  have norm : m.z/(m.z+m.w) + m.w/(m.z+m.w) = 1 := by
    rw [← add_div,div_self (add_pos m.hz m.hw).ne']
  refine ⟨eq_neg_of_add_eq_zero_left tip,?_⟩
  conv_lhs => rw [m.inside]
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at xt cross ⊢
  linear_combination m.t * xt + m.m * cross + X E * m.sumq + (m.m * X E) * norm

theorem Marker.distance_ratio (m : Marker E Q F G T) (xt : X (T-E) = 0) (xf : X (F-E) ≠ 0) :
    |X (Q-E)| / |X (F-E)| = m.l * m.w / m.z := by
  obtain ⟨eg,eq⟩ := m.transverse xt
  have he := congrArg abs eg
  simp only [abs_mul,abs_neg,abs_of_pos m.hz,abs_of_pos m.hw] at he
  rw [eq,abs_mul,abs_of_pos m.hl,div_eq_div_iff (abs_ne_zero.mpr xf) m.hz.ne']
  linear_combination m.l * he

def Narrow (E Q F G T : Space) (B : ℝ) : Prop :=
  ∃ m : Marker E Q F G T, m.l*m.w < B*m.z

theorem Narrow.bound (h : Narrow E Q F G T B) (xt : X (T-E) = 0) (xf : X (F-E) ≠ 0) :
    |X (Q-E)| / |X (F-E)| < B := by
  obtain ⟨m,lt⟩ := h
  rw [m.distance_ratio xt xf]
  exact (div_lt_iff₀ m.hz).mpr lt

private def margin (B : ℝ) (p : Coeff × Coeff) :=
  B*p.2.2.1 - (p.1.2.1*p.2.2.2.1 - p.1.2.2.1*p.2.2.1)

private theorem margin_eq (m : Marker E Q F G T)
    (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) :
    margin B (coeff E M F G Q,coeff E M F G T) = B*m.z - m.l*m.w := by
  obtain ⟨q,t⟩ := nom_eq (C := 0) (t := m.t) (l := m.l) (m := m.m)
    (V := Q) span m.hz m.hw m.sumd (by simpa using m.sumq) m.tip (by simpa using m.inside)
  rw [q,t]
  simp only [margin,nomV,nomD]
  ring

theorem Narrow.open_in_plane (h : Narrow E Q F G T B)
    (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) (off : H M ≠ s) :
    ∀ᶠ p : Space × Space × Space × Space × Space in 𝓝 (E,Q,F,G,T),
      H p.1 = s → H p.2.1 = s → H p.2.2.1 = s → H p.2.2.2.1 = s → H p.2.2.2.2 = s →
      Submodule.span ℝ {M-p.1,p.2.2.1-p.1,p.2.2.2.1-p.1} = ⊤ ∧
      Narrow p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 B := by
  obtain ⟨m,lt⟩ := h
  have id' := tendsto_id (x := 𝓝 (E,Q,F,G,T))
  have e := id'.fst_nhds
  have f := id'.snd_nhds.snd_nhds.fst_nhds
  have g := id'.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have v := tendsto_coeff span e tendsto_const_nhds f g id'.snd_nhds.fst_nhds
  have d := tendsto_coeff span e tendsto_const_nhds f g id'.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have cm : Continuous (margin B) := by unfold margin; fun_prop
  have pos := ((cm.tendsto _).comp (v.prodMk_nhds d)).eventually_const_lt
    (by rw [margin_eq m span]; exact sub_pos.mpr lt : 0 < margin B (coeff E M F G Q,coeff E M F G T))
  filter_upwards [marker_open m span off,pos] with p ok good he hq hf hg ht
  obtain ⟨sp,⟨mk⟩⟩ := ok he hq hf hg ht
  refine ⟨sp,mk,sub_pos.mp ?_⟩
  rw [← margin_eq mk sp]
  exact good

end
end Tame.Triangle

module

public import Tame.Realization

@[expose] public section

/-!
# Simultaneous lateral displacements on a planar piece

A two-sided contact covers an interval of signed values inside any
prescribed neighborhood. A single exceptional contact can therefore
select the sign of the common scale and can even approach along a
disconnected subset of the plane section. Zero increments fix their
parameters exactly.
-/

namespace Tame.Triangle
open Filter Set Topology

private theorem lateral_two {g : ℝ → ℝ} (cg : Continuous g) {t z ε : ℝ} (pos : 0 < ε)
    {Q : ℝ → Prop} (near : ∀ᶠ x in 𝓝 t, Q x)
    (neg : ∃ᶠ x in 𝓝 t, g x < 0) (plus : ∃ᶠ x in 𝓝 t, 0 < g x) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ x, dist x t < ε ∧ Q x ∧ g x = r*z := by
  obtain ⟨δ,hd,small⟩ := Metric.eventually_nhds_iff.mp
    (near.and (Metric.ball_mem_nhds t pos))
  obtain ⟨l,hl,dl⟩ := (neg.and_eventually (Metric.ball_mem_nhds t hd)).exists
  obtain ⟨u,hu,du⟩ := (plus.and_eventually (Metric.ball_mem_nhds t hd)).exists
  have lim : Tendsto (fun r : ℝ => r*z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.mul_const z).tendsto (0 : ℝ)
  filter_upwards [lim.eventually (Ioo_mem_nhds hl hu)] with r hr
  obtain ⟨x,hx,eq⟩ := (convex_ball t δ).isPreconnected.intermediate_value
    dl du cg.continuousOn (show r*z ∈ Icc (g l) (g u) from ⟨hr.1.le,hr.2.le⟩)
  exact ⟨x,(small hx).2,(small hx).1,eq⟩

/-- The exceptional contact can approach the axis on either side.
The remaining contacts match its scale by continuity. -/
theorem lateral_choice {ι : Type} [Fintype ι]
    (K : Knot) (t h : ι → ℝ) (k : ι) (X : Space →ₗ[ℝ] ℝ) (a : ℝ)
    (n : Space) (P : Set Space) (on : ∀ i, K.curve (t i) ∈ P)
    (axis : ∀ i, X (K.curve (t i)) = a)
    (two : ∀ i, i ≠ k → h i ≠ 0 → (∀ᶠ x in 𝓝 (t i), K.curve x ∈ P) ∧
      (∃ᶠ x in 𝓝 (t i), X (K.curve x) < a) ∧ (∃ᶠ x in 𝓝 (t i), a < X (K.curve x)))
    (side : h k ≠ 0 → ∃ᶠ x in 𝓝 (t k), K.curve x ∈ P ∧ X (K.curve x) ≠ a)
    (U : Set (ι → ℝ)) (V : Set (ι → Space))
    (hu : U ∈ 𝓝 t) (hv : V ∈ 𝓝 (fun i => K.curve (t i) + h i • n)) :
    ∃ (r : ℝ) (u : ι → ℝ), r ≠ 0 ∧ u ∈ U ∧ (∀ i, K.curve (u i) ∈ P) ∧
      (∀ i, h i = 0 → u i = t i) ∧
      (fun i => Realization.scale X a n r⁻¹ (K.curve (u i))) ∈ V := by
  let g := fun s => X (K.curve s) - a
  have cg : Continuous g := (X.continuous_of_finiteDimensional.comp K.continuous).sub
    continuous_const
  have gt (i) : g (t i) = 0 := sub_eq_zero.mpr (axis i)
  let v := fun u : ι → ℝ => fun i => K.curve (u i) + (h i - g (u i)) • n
  have cv : Continuous v := continuous_pi fun i =>
    (K.continuous.comp (continuous_apply i)).add
      ((continuous_const.sub (cg.comp (continuous_apply i))).smul continuous_const)
  have base : V ∈ 𝓝 (v t) := by simpa only [v,gt,sub_zero] using hv
  have good : ∀ᶠ u in 𝓝 t, u ∈ U ∧ v u ∈ V :=
    (eventually_mem_set.mpr hu).and ((cv.tendsto t).eventually (eventually_mem_set.mpr base))
  obtain ⟨ε,he,within⟩ := Metric.eventually_nhds_iff.mp good
  let pick (i : ι) (r : ℝ) := ∃ x, dist x (t i) < ε ∧ K.curve x ∈ P ∧
    (h i = 0 → x = t i) ∧ g x = r*h i
  have fixed (i : ι) (hz : h i = 0) (r : ℝ) : pick i r :=
    ⟨t i,by simpa, on i,fun _ => rfl,by rw [gt,hz,mul_zero]⟩
  have joint : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, i ≠ k → pick i r := by
    refine eventually_all.mpr fun i => ?_
    by_cases same : i = k
    · exact Eventually.of_forall fun _ ne => (ne same).elim
    by_cases hz : h i = 0
    · exact Eventually.of_forall fun r _ => fixed i hz r
    obtain ⟨near,lo,hi⟩ := two i same hz
    have neg : ∃ᶠ x in 𝓝 (t i), g x < 0 := lo.mono fun _ lt => sub_neg.mpr lt
    have plus : ∃ᶠ x in 𝓝 (t i), 0 < g x := hi.mono fun _ lt => sub_pos.mpr lt
    filter_upwards [lateral_two (z := h i) cg he near neg plus] with r hr _
    obtain ⟨x,hx,hp,hg⟩ := hr
    exact ⟨x,hx,hp,fun eq => (hz eq).elim,hg⟩
  have all : ∃ r : ℝ, r ≠ 0 ∧ pick k r ∧ ∀ i, i ≠ k → pick i r := by
    by_cases hk : h k = 0
    · have J : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, i ≠ k → pick i r :=
        joint.filter_mono nhdsWithin_le_nhds
      obtain ⟨r,hr,pr⟩ := (J.and self_mem_nhdsWithin).exists
      exact ⟨r,(show 0 < r from pr).ne',fixed k hk r,hr⟩
    have lim : Tendsto (fun x => g x / h k) (𝓝 (t k)) (𝓝 0) := by
      simpa only [gt,zero_div] using (cg.div_const (h k)).tendsto (t k)
    obtain ⟨x,⟨xp,xa⟩,dx,ok⟩ := ((side hk).and_eventually
      ((eventually_mem_set.mpr (Metric.ball_mem_nhds (t k) he)).and (lim.eventually joint))).exists
    exact ⟨g x / h k,div_ne_zero (sub_ne_zero.mpr xa) hk,
      ⟨x,dx,xp,fun eq => (hk eq).elim,(div_mul_cancel₀ _ hk).symm⟩,ok⟩
  obtain ⟨r,hr,pk,ps⟩ := all
  have each (i) : pick i r := by
    by_cases eq : i = k
    · exact eq.symm ▸ pk
    exact ps i eq
  unfold pick at each
  choose u close plane zero heights using each
  obtain ⟨uin,vin⟩ := within ((dist_pi_lt_iff he).mpr close)
  refine ⟨r,u,hr,uin,plane,zero,?_⟩
  have eq : (fun i => Realization.scale X a n r⁻¹ (K.curve (u i))) = v u := by
    funext i
    change K.curve (u i) + ((r⁻¹ - 1)*g (u i)) • n =
      K.curve (u i) + (h i - g (u i)) • n
    rw [heights,sub_mul,one_mul,inv_mul_cancel_left₀ hr]
  rwa [eq]

end Tame.Triangle

module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A threshold selected simultaneously on all records

The closed set of failures of the prescribed open conditions has compact
image in physical space. Avoiding that image lets one use a *single*
positive marker and threshold for the entire compact family.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology
noncomputable section

def ramp (σ x : ℝ) : ℝ := max (-1) (min 1 (x / (σ/4)))

theorem ramp_cont (σ : ℝ) : Continuous (ramp σ) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const _))

theorem ramp_mem (σ x : ℝ) : ramp σ x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

variable {σ x : ℝ}

theorem ramp_mono (hσ : 0 < σ) : Monotone (ramp σ) :=
  fun _ _ le => max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right le (by linarith)))

theorem ramp_one (hσ : 0 < σ) (h : σ/4 ≤ x) : ramp σ x = 1 := by
  have eq : 1 ≤ x / (σ/4) := (le_div_iff₀ (by linarith : 0 < σ/4)).mpr (by simpa)
  rw [ramp,min_eq_left eq,max_eq_right (by linarith : (-1 : ℝ) ≤ 1)]

theorem ramp_neg_one (hσ : 0 < σ) (h : x ≤ -(σ/4)) : ramp σ x = -1 := by
  have eq : x / (σ/4) ≤ -1 := (div_le_iff₀ (by linarith : 0 < σ/4)).mpr (by simpa)
  exact max_eq_left (le_trans (min_le_right _ _) eq)

theorem ramp_pos (hσ : 0 < σ) : 0 < ramp σ x ↔ 0 < x := by
  have d : 0 < σ/4 := by linarith
  simp [ramp,lt_div_iff₀ d]

theorem ramp_neg (hσ : 0 < σ) : ramp σ x < 0 ↔ x < 0 := by
  have d : 0 < σ/4 := by linarith
  simp [ramp,div_lt_iff₀ d]

theorem ramp_zero (hσ : 0 < σ) : ramp σ x = 0 ↔ x = 0 := by
  rw [le_antisymm_iff,← not_lt,← not_lt, ramp_pos hσ,ramp_neg hσ]
  simp [le_antisymm_iff]

variable {Z B X : Type*} [TopologicalSpace Z] [TopologicalSpace B]
  [TopologicalSpace X] [T2Space X] [T2Space B] [NormalSpace B]

/-- An open condition on records true over a point persists over a whole
short segment of the curve, uniformly in the record. -/
theorem short_segment {S G : Set Z} (compact : IsCompact S) (good : IsOpen G)
    {hit : Z → X} (ch : Continuous hit) {p : ℝ → X} (cp : Continuous p)
    {t : ℝ} (atP : ∀ z ∈ S, hit z = p t → z ∈ G) :
    ∀ᶠ r in 𝓝 t, ∀ z ∈ S, hit z ∈ p '' Icc t r → z ∈ G := by
  let C := hit '' (S ∩ Gᶜ)
  have cC : IsCompact C := (compact.inter_right good.isClosed_compl).image ch
  have away : p t ∉ C := by
    rintro ⟨z,⟨hz,bad⟩,eq⟩
    exact bad (atP z hz eq)
  have mem := (cC.isClosed.isOpen_compl.preimage cp).mem_nhds (x := t) away
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp mem
  filter_upwards [gt_mem_nhds (show t < t+ε by linarith)] with r hr
  rintro z hz ⟨u,hu,eq⟩
  by_contra fail
  have hu' : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  exact sub hu' ⟨z,⟨hz,fail⟩,eq.symm⟩

/-- Raise a continuous floor to at least a prescribed level outside
an open set, preserving the floor along a specified compact subset. -/
theorem raise_threshold {C U : Set B} (compact : IsCompact C)
    (oU : IsOpen U) (sub : C ⊆ U) {T₀ : B → ℝ} (cT : Continuous T₀) (high : ℝ) :
    ∃ T : B → ℝ, Continuous T ∧ (∀ b, T₀ b ≤ T b) ∧
      (∀ b, b ∉ U → high ≤ T b) ∧ EqOn T T₀ C := by
  obtain ⟨f,zero,one,bound⟩ := exists_continuous_zero_one_of_isClosed compact.isClosed
    oU.isClosed_compl (disjoint_left.mpr fun _ h h' => h' (sub h))
  refine ⟨fun b => T₀ b + f b * max 0 (high - T₀ b),
    cT.add (f.continuous.mul (continuous_const.max (continuous_const.sub cT))),?_,?_,?_⟩
  · exact fun b => le_add_of_nonneg_right (mul_nonneg (bound b).1 (le_max_left _ _))
  · intro b hb
    have e : f b = 1 := one hb
    simp only [e,one_mul]
    linarith [le_max_right (0:ℝ) (high - T₀ b)]
  intro b hb
  have e : f b = 0 := zero hb
  simp only [e,zero_mul,add_zero]

/-- The station bound, choice of marker and interpolation are uniform
even when several records over the same base realize the selected hit. -/
theorem threshold {S : Set Z} (compact : IsCompact S)
    {hit : Z → X} (ch : Continuous hit) {p : ℝ → X} (cp : Continuous p)
    {base : Z → B} (cb : Continuous base) {station : Z → ℝ} (cs : Continuous station)
    {T₀ : B → ℝ} (cT : Continuous T₀) {U : Set B} (oU : IsOpen U)
    {t δ : ℝ} {marker : ℝ → Prop} (freq : ∃ᶠ r in 𝓝 t, marker r)
    (atP : ∀ z ∈ S, hit z = p t → base z ∈ U ∧ |station z - T₀ (base z)| < δ)
    (high : ℝ) :
    ∃ (r : ℝ) (T : B → ℝ), marker r ∧ Continuous T ∧
      (∀ b, T₀ b ≤ T b) ∧ (∀ b, b ∉ U → high ≤ T b) ∧
      ∀ z ∈ S, hit z ∈ p '' Icc t r →
        base z ∈ U ∧ |station z - T₀ (base z)| < δ ∧ T (base z) = T₀ (base z) := by
  let G := base ⁻¹' U ∩ {z | |station z - T₀ (base z)| < δ}
  have good : IsOpen G := (oU.preimage cb).inter
    (isOpen_lt (cs.sub (cT.comp cb)).abs continuous_const)
  obtain ⟨r,mr,ok⟩ := (freq.and_eventually (short_segment compact good ch cp atP)).exists
  let C := base '' (S ∩ hit ⁻¹' (p '' Icc t r))
  have cC : IsCompact C := (compact.inter_right
    ((isCompact_Icc.image cp).isClosed.preimage ch)).image cb
  have sub : C ⊆ U := by
    rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    exact (ok z hz h).1
  obtain ⟨T,cont,above,out,eq⟩ := raise_threshold cC oU sub cT high
  exact ⟨r,T,mr,cont,above,out,fun z hz h =>
    ⟨(ok z hz h).1,(ok z hz h).2,eq ⟨z,⟨hz,h⟩,rfl⟩⟩⟩

end
end Tame.Ray.Box.Mixed.Sweep

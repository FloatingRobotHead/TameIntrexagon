module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Distance integrals in §§1–2 of *Inscribed trefoils on tame knots*.

The parameter space of bases is arbitrary. For example it can be a closed
annulus times a box. The unperturbed ray is represented by a family of
unit-speed lines S; its nonnegative stations are used for the geometry.
All integrals are computed before perturbing the rays. No assertions here
about how often a ray hits the knot are needed.
-/

noncomputable section
open Set Filter Metric

namespace Tame.Ray

variable {X Z : Type*} [MetricSpace X]

/-- Primitive of a continuous nonnegative function, including its orientation. -/
def primitive (d : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, d s

theorem primitive_sub {d : ℝ → ℝ} (hd : Continuous d) (a b : ℝ) :
    primitive d b - primitive d a = ∫ s in a..b, d s := by
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable 0 a) (hd.intervalIntegrable a b)).symm

theorem primitive_mono {d : ℝ → ℝ} (hd : Continuous d) (hn : ∀ s, 0 ≤ d s) :
    Monotone (primitive d) := by
  intro a b hab
  rw [← sub_nonneg, primitive_sub hd]
  exact intervalIntegral.integral_nonneg_of_forall hab hn

/-- If the primitive is constant across a nondegenerate interval, its
integrand vanishes *everywhere* there, including at the endpoints. -/
theorem primitive_eq_iff {d : ℝ → ℝ} (hd : Continuous d) (hn : ∀ s, 0 ≤ d s)
    {a b : ℝ} (hab : a < b) :
    primitive d a = primitive d b ↔ ∀ s ∈ Icc a b, d s = 0 := by
  have diff := primitive_sub hd a b
  constructor
  · intro he s hs
    by_contra hs'
    have hp := (hn s).lt_of_ne (Ne.symm hs')
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (f := fun _ => (0 : ℝ)) continuousOn_const hd.continuousOn
      (fun t _ => hn t) ⟨s, hs, hp⟩
    rw [intervalIntegral.integral_zero] at hi
    linarith
  · intro h
    have hi : (∫ t in a..b, d t) = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hab.le]
        exact h)
    rw [intervalIntegral.integral_zero] at hi
    linarith

private theorem integral_linear (a b : ℝ) :
    (∫ s in a..b, s) = (b ^ 2 - a ^ 2) / 2 := by
  have hs := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (fun x : ℝ => x) (a + b)
  rw [add_sub_cancel_right, add_sub_cancel_left,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hs
  change (b - a) * (a + b) - (∫ s in a..b, s) = (∫ s in a..b, s) at hs
  linarith

/-- G in the paper. The integrand is distance to the whole compact knot. -/
def progress (K : Set X) (S : Z → ℝ → X) (z : Z) (t : ℝ) : ℝ :=
  primitive (fun s => infDist (S z s) K) t

variable {K : Set X} {S : Z → ℝ → X} {z : Z}

@[simp] theorem progress_zero : progress K S z 0 = 0 := by
  simp [progress, primitive]

theorem continuous_progress [TopologicalSpace Z] (hS : Continuous S.uncurry) :
    Continuous (progress K S).uncurry := by
  exact intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun z s => infDist (S z s) K) ((continuous_infDist_pt K).comp hS)

theorem progress_mono (hs : Isometry (S z)) :
    Monotone (progress K S z) :=
  primitive_mono ((continuous_infDist_pt K).comp hs.continuous)
    (fun _ => infDist_nonneg)

theorem progress_upper (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) : progress K S z t ≤ t ^ 2 / 2 := by
  have hd := (continuous_infDist_pt K).comp hs.continuous
  calc
    progress K S z t ≤ (∫ r in (0 : ℝ)..t, r) := by
      apply intervalIntegral.integral_mono_on ht (hd.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _)
      intro r hr
      have hi := infDist_le_dist_of_mem (x := S z r) h0
      rw [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hi
      exact hi
    _ = t ^ 2 / 2 := by rw [integral_linear]; ring

/-- A single excursion, anywhere in the prefix, incurs a quadratic cost. -/
theorem progress_lower (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t r u : ℝ} (hr : r ∈ Icc 0 t) (hu : 0 ≤ u) (hit : u ≤ infDist (S z r) K) :
    u ^ 2 / 2 ≤ progress K S z t := by
  have hd : Continuous (fun s => infDist (S z s) K) :=
    (continuous_infDist_pt K).comp hs.continuous
  have hru : u ≤ r := by
    have hi := hit.trans (infDist_le_dist_of_mem h0)
    rwa [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hi
  have hcost : (∫ s in r-u..r, s - (r-u)) = u ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      integral_linear, intervalIntegral.integral_const, smul_eq_mul]
    ring
  calc
    u ^ 2 / 2 = (∫ s in r-u..r, s - (r-u)) := hcost.symm
    _ ≤ ∫ s in r-u..r, infDist (S z s) K := by
      apply intervalIntegral.integral_mono_on (sub_le_self _ hu)
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)
        (hd.intervalIntegrable _ _)
      intro s hs'
      have hl := infDist_le_infDist_add_dist (s := K) (x := S z r) (y := S z s)
      rw [hs.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'.2)] at hl
      change s - (r - u) ≤ infDist (S z s) K
      linarith
    _ = progress K S z r - progress K S z (r-u) := (primitive_sub hd _ _).symm
    _ ≤ progress K S z r := sub_le_self _ (by
      simpa using progress_mono (K := K) hs (sub_nonneg.mpr hru))
    _ ≤ progress K S z t := progress_mono hs hr.2

/-- At M = diam K + 2 the ray has made at least one excursion of length 2. -/
theorem terminal_progress (hK : IsCompact K) (hs : Isometry (S z)) (h0 : S z 0 ∈ K) :
    2 ≤ progress K S z (diam K + 2) := by
  have hM : 0 ≤ diam K + 2 := by linarith [diam_nonneg (s := K)]
  have h := dist_le_infDist_add_diam (x := S z (diam K + 2)) hK.isBounded h0
  rw [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hM] at h
  have hu : 2 ≤ infDist (S z (diam K + 2)) K := by linarith
  have hbound := progress_lower hs h0 ⟨hM, le_rfl⟩ (by norm_num) hu
  linarith

/-- Every counted station lies at least ρ along the ray. -/
theorem counted_ge (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t ρ : ℝ} (ht : 0 ≤ t) (hc : ρ ^ 2 / 2 ≤ progress K S z t) :
    ρ ≤ t := by
  have hh := hc.trans (progress_upper hs h0 ht)
  by_contra! h
  nlinarith

/-- Parameter-dependent monotone level selection. Even a constant interval
in the original primitive presents no difficulty after adding a positive slope. -/
theorem continuous_level [TopologicalSpace Z] {F : Z → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hmono : ∀ z, StrictMono (F z))
    {a b c : ℝ} (hab : a ≤ b) (hleft : ∀ z, F z a < c) (hright : ∀ z, c < F z b) :
    ∃ f : Z → ℝ, Continuous f ∧
      (∀ z, f z ∈ Ioo a b) ∧ ∀ z t, F z t = c ↔ t = f z := by
  have hex : ∀ z, ∃ t ∈ Icc a b, F z t = c := fun z =>
    intermediate_value_Icc hab (hF.uncurry_left z).continuousOn
      ⟨(hleft z).le, (hright z).le⟩
  choose f hf using hex
  have eq (z : Z) : F z (f z) = c := (hf z).2
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    have cont (t : ℝ) : Continuous fun w => F w t := hF.comp (Continuous.prodMk_left t)
    apply tendsto_order.mpr
    constructor
    · intro t ht
      have lt := (hmono z) ht
      rw [eq] at lt
      exact ((cont t).tendsto z |>.eventually_lt_const lt).mono fun w hw =>
        (hmono w).lt_iff_lt.mp (hw.trans_eq (eq w).symm)
    · intro t ht
      have lt := (hmono z) ht
      rw [eq] at lt
      exact ((cont t).tendsto z |>.eventually_const_lt lt).mono fun w hw =>
        (hmono w).lt_iff_lt.mp ((eq w).trans_lt hw)
  · intro z
    exact ⟨(hmono z).lt_iff_lt.mp ((hleft z).trans_eq (eq z).symm),
      (hmono z).lt_iff_lt.mp ((eq z).trans_lt (hright z))⟩
  · intro z t
    rw [← eq z, (hmono z).injective.eq_iff]

/-- The left side of the paper's equation for f, with M = diam K + 2. -/
def tilted (K : Set X) (S : Z → ℝ → X) (ρ : ℝ) (z : Z) (t : ℝ) : ℝ :=
  progress K S z t + ρ ^ 2 * t / (2 * (diam K + 2))

theorem tilted_strictMono (hs : Isometry (S z)) {ρ : ℝ} (hp : 0 < ρ) :
    StrictMono (tilted K S ρ z) := by
  have hden : 0 < 2 * (diam K + 2) := by linarith [diam_nonneg (s := K)]
  intro s t hst
  exact add_lt_add_of_le_of_lt (progress_mono hs hst.le)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst (sq_pos_of_pos hp)) hden)

/-- The cutoff is unique, continuous and usable simultaneously for all
perturbations within ρ/2. Beyond it the integral test holds, and up to it
the perturbed ray is inside the open 2ρ-neighborhood of the knot. -/
structure IsCutoff [TopologicalSpace Z] (K : Set X) (S : Z → ℝ → X) (ρ : ℝ)
    (f : Z → ℝ) : Prop where
  continuous : Continuous f
  bounds : ∀ z, f z ∈ Ioo 0 (diam K + 2)
  equation : ∀ z t, tilted K S ρ z t = ρ ^ 2 ↔ t = f z
  counted : ∀ z t, f z ≤ t → ρ ^ 2 / 2 ≤ progress K S z t
  tube : ∀ z t, t ∈ Icc 0 (f z) → ∀ x, dist x (S z t) ≤ ρ / 2 →
    ∃ y ∈ K, dist x y < 2 * ρ

theorem existsUnique_cutoff [TopologicalSpace Z] (hK : IsCompact K)
    (hS : Continuous S.uncurry) (hs : ∀ z, Isometry (S z)) (h0 : ∀ z, S z 0 ∈ K)
    {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1 / 10) :
    ∃! f : Z → ℝ, IsCutoff K S ρ f := by
  have hM : 0 < diam K + 2 := by linarith [diam_nonneg (s := K)]
  have hden : 0 < 2 * (diam K + 2) := by linarith
  have hcont : Continuous (tilted K S ρ).uncurry :=
    (continuous_progress (K := K) hS).add
      ((continuous_const.mul continuous_snd).div_const _)
  have hlt (z : Z) : tilted K S ρ z 0 < ρ ^ 2 := by
    simpa [tilted] using sq_pos_of_pos hp
  have hgt (z : Z) : ρ ^ 2 < tilted K S ρ z (diam K + 2) := by
    have ht := terminal_progress hK (hs z) (h0 z)
    have hpos := div_pos (mul_pos (sq_pos_of_pos hp) hM) hden
    unfold tilted
    nlinarith
  obtain ⟨f, cf, bf, ef⟩ := continuous_level hcont
    (fun z => tilted_strictMono (hs z) hp) hM.le hlt hgt
  refine ⟨f, ⟨cf, bf, ef, ?_, ?_⟩, ?_⟩
  · intro z t ht
    apply le_trans _ (progress_mono (hs z) ht)
    have e := (ef z (f z)).mpr rfl
    unfold tilted at e
    have e' : ρ ^ 2 * f z / (2 * (diam K + 2)) ≤ ρ ^ 2 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left (bf z).2.le (sq_nonneg ρ)]
    linarith
  · intro z t ht x hx
    have e := (ef z (f z)).mpr rfl
    unfold tilted at e
    have ht0 := div_pos (mul_pos (sq_pos_of_pos hp) (bf z).1) hden
    have hbound := progress_lower (hs z) (h0 z) ht
      (infDist_nonneg (x := S z t) (s := K)) le_rfl
    have hnear : infDist (S z t) K < 3 * ρ / 2 := by
      by_contra! hn
      nlinarith
    apply (infDist_lt_iff ⟨_, h0 z⟩).mp
    have hi := infDist_le_infDist_add_dist (x := x) (y := S z t) (s := K)
    linarith
  · intro g hg
    ext z
    exact (ef z (g z)).mp ((hg.equation z (g z)).mpr rfl)


section StraightIntervals

/-- The unnormalized coordinate along the curve. -/
def lineMass (γ : ℝ → X) (L : Set X) : ℝ → ℝ :=
  primitive (fun s => infDist (γ s) L)

/-- A real lift of the paper's normalized coordinate on the period [0,1]. -/
def lineCoordinate (γ : ℝ → X) (L : Set X) (t : ℝ) : ℝ :=
  lineMass γ L t / lineMass γ L 1

variable {γ : ℝ → X} {L : Set X}

theorem lineMass_eq_iff (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    {a b : ℝ} (hab : a < b) :
    lineMass γ L a = lineMass γ L b ↔ ∀ s ∈ Icc a b, γ s ∈ L := by
  rw [lineMass, primitive_eq_iff (d := fun s => infDist (γ s) L) ((continuous_infDist_pt L).comp hγ)
    (fun _ => infDist_nonneg) hab]
  simp only [hc.mem_iff_infDist_zero hne]

theorem lineMass_mono (hγ : Continuous γ) : Monotone (lineMass γ L) :=
  primitive_mono ((continuous_infDist_pt L).comp hγ) (fun _ => infDist_nonneg)

@[simp] theorem lineMass_zero : lineMass γ L 0 = 0 := by simp [lineMass, primitive]

theorem lineMass_pos (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    (hoff : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L) : 0 < lineMass γ L 1 := by
  have h := lineMass_mono (L := L) hγ zero_le_one
  have hn : lineMass γ L 0 ≠ lineMass γ L 1 := by
    obtain ⟨s, hs, hnot⟩ := hoff
    exact fun he => hnot ((lineMass_eq_iff hγ hc hne zero_lt_one).mp he s hs)
  simpa using h.lt_of_ne hn

theorem lineCoordinate_properties (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    (hoff : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L) :
    lineCoordinate γ L 0 = 0 ∧ lineCoordinate γ L 1 = 1 ∧
    Monotone (lineCoordinate γ L) ∧
    ∀ a b, a < b →
      (lineCoordinate γ L a = lineCoordinate γ L b ↔ ∀ s ∈ Icc a b, γ s ∈ L) := by
  have hp := lineMass_pos hγ hc hne hoff
  refine ⟨by simp [lineCoordinate], div_self hp.ne', ?_, ?_⟩
  · intro a b hab
    exact div_le_div_of_nonneg_right (lineMass_mono hγ hab) hp.le
  · intro a b hab
    exact (div_left_inj' hp.ne').trans (lineMass_eq_iff hγ hc hne hab)

private theorem continuous_normalized [TopologicalSpace Z] [CompactSpace Z]
    {m : Z → ℝ → ℝ} (hm : Continuous m.uncurry) (hp : ∀ z, 0 < m z 1) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ z, ε ≤ m z 1) ∧
    Continuous (fun p : Z × ℝ => m p.1 p.2 / m p.1 1) := by
  have h1 : Continuous fun z => m z 1 :=
    hm.comp (Continuous.prodMk_left (1 : ℝ))
  refine ⟨?_, hm.div (g := fun p : Z × ℝ => m p.1 1)
    (h1.comp continuous_fst) (fun p => (hp p.1).ne')⟩
  by_cases hh : (univ : Set Z).Nonempty
  · obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn hh h1.continuousOn
    exact ⟨_, hp z, fun w => hz (mem_univ w)⟩
  · exact ⟨1, zero_lt_one, fun w => (hh ⟨w, mem_univ w⟩).elim⟩

/-- For a compact parameterized family of closed sets with continuous
point-to-set distance, the normalization is uniformly safe. The application
is to the lines meeting a fixed closed ball containing the knot. -/
theorem lineCoordinate_family [TopologicalSpace Z] [CompactSpace Z]
    {L : Z → Set X} (hγ : Continuous γ)
    (hc : ∀ z, IsClosed (L z)) (hne : ∀ z, (L z).Nonempty)
    (hoff : ∀ z, ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L z)
    (hd : Continuous fun p : Z × X => infDist p.2 (L p.1)) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ z, ε ≤ lineMass γ (L z) 1) ∧
    Continuous (fun p : Z × ℝ => lineCoordinate γ (L p.1) p.2) := by
  exact continuous_normalized (m := fun z => lineMass γ (L z))
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := MeasureTheory.volume) (a₀ := 0) (f := fun z s => infDist (γ s) (L z))
      (hd.comp (continuous_fst.prodMk (hγ.comp continuous_snd))))
    (fun z => lineMass_pos hγ (hc z) (hne z) (hoff z))

end StraightIntervals

section Hits
variable {X Z T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace T]
variable {γ : T → X} {S : Z → ℝ → X}

/-- With a uniform perturbation budget ρ/2, all counted hits on γ are
uniformly separated in parameter from every starting point at a nonpositive
station. This applies to both defining points of a secant. -/
theorem parameter_clearance (hγ : Continuous γ) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/4 ∧
      ∀ (z : Z), Isometry (S z) → S z 0 ∈ range γ →
      ∀ (s t : ℝ) (a b : T), s ≤ 0 → 0 ≤ t →
        S z s = γ a → dist (γ b) (S z t) ≤ ρ/2 →
        ρ ^ 2 / 2 ≤ progress (range γ) S z t → 2*τ < dist a b := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hγ) (ρ/2) (by linarith)
  refine ⟨min (δ/3) (1/8), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro z hs hzero s t a b hleft hright ha hb hc
  by_contra! h
  have hd := hcont (a := a) (b := b) (by linarith [min_le_left (δ/3) (1/8)])
  have hg := dist_triangle (γ a) (γ b) (S z t)
  rw [← ha, hs.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : s-t ≤ 0)] at hg
  rw [← ha] at hd
  linarith [counted_ge hs hzero hright hc]

variable [TopologicalSpace Z] [CompactSpace Z] {u : Z × T → X}

/-- Closed relations in base and curve parameter describing two colors.
They are to be applied to the trimmed parameter arcs, away from their ends. -/
theorem uniform_station_separation (hu : Continuous u)
    {A B : Set (Z × T)} (hA : IsClosed A) (hB : IsClosed B) 
    (hinj : ∀ z a b, (z,a) ∈ A → (z,b) ∈ B → u (z,a) ≠ u (z,b))
    (hS : ∀ z, Isometry (S z)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (z : Z) (a b : T) (r s : ℝ), (z,a) ∈ A → (z,b) ∈ B →
      dist (u (z,a)) (S z r) ≤ σ → dist (u (z,b)) (S z s) ≤ σ →
      σ ≤ dist a b ∧ σ ≤ |r - s| := by
  let D := {p : Z × T × T | (p.1,p.2.1) ∈ A ∧ (p.1,p.2.2) ∈ B}
  have hdcomp : IsCompact D :=
    ((hA.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (hB.preimage (continuous_fst.prodMk continuous_snd.snd))).isCompact
  let g := fun p : Z × T × T =>
    min (dist p.2.1 p.2.2) (dist (u (p.1,p.2.1)) (u (p.1,p.2.2)) / 3)
  have hg : Continuous g :=
    (continuous_snd.fst.dist continuous_snd.snd).min
      (((hu.comp (continuous_fst.prodMk continuous_snd.fst)).dist (hu.comp (continuous_fst.prodMk continuous_snd.snd))).div_const 3)
  have hpos (p) (hp : p ∈ D) : 0 < g p := by
    have hne : p.2.1 ≠ p.2.2 := fun e =>
      hinj p.1 p.2.1 p.2.2 hp.1 hp.2 (by rw [e])
    exact lt_min (dist_pos.mpr hne) (div_pos (dist_pos.mpr (hinj p.1 p.2.1 p.2.2 hp.1 hp.2)) (by norm_num))
  by_cases hne : D.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hdcomp.exists_isMinOn hne hg.continuousOn
    refine ⟨g p, hpos p hp, ?_⟩
    intro z a b r s ha hb hra hsb
    have hle : g p ≤ min (dist a b) (dist (u (z,a)) (u (z,b))/3) :=
      hmin (show (z,a,b) ∈ D from ⟨ha,hb⟩)
    refine ⟨(le_min_iff.mp hle).1, ?_⟩
    have htriangle := dist_triangle (u (z,a)) (S z r) (u (z,b))
    have htriangle' := dist_triangle (S z r) (S z s) (u (z,b))
    rw [(hS z).dist_eq, Real.dist_eq, dist_comm (S z s) (u (z,b))] at htriangle'
    linarith [(le_min_iff.mp hle).2]
  · exact ⟨1, zero_lt_one, fun z a b _ _ ha hb => (hne ⟨(z,a,b),ha,hb⟩).elim⟩

/-- The set of hits of a given closed color relation after a moving cutoff. -/
def hitSet (C : Set (Z × T)) (u : Z × T → X) (R : Z → ℝ → X) (f : Z → ℝ)
    (M : ℝ) : Set (Z × ℝ) :=
  {p | p.2 ∈ Icc (f p.1) M ∧ ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)}

theorem compact_hits {C : Set (Z × T)} (hC : IsClosed C) (hu : Continuous u)
    {R : Z → ℝ → X} (hR : Continuous R.uncurry)
    {f : Z → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (M : ℝ) :
    IsCompact (hitSet C u R f M) := by
  have hroot : IsClosed {p : Z × ℝ | ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)} := by
    let D := {q : (Z × ℝ) × T | (q.1.1,q.2) ∈ C ∧ R q.1.1 q.1.2 = u (q.1.1,q.2)}
    have hD : IsClosed D :=
      (hC.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq (hR.comp continuous_fst) (hu.comp (continuous_fst.fst.prodMk continuous_snd)))
    have he : {p : Z × ℝ | ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)} = Prod.fst '' D := by
      ext p
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨(p,a),⟨ha,h⟩,rfl⟩
      · rintro ⟨⟨p,a⟩,h,rfl⟩
        exact ⟨a,h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace D hD
  have hbound : IsClosed {p : Z × ℝ | p.2 ∈ Icc (f p.1) M} :=
    (isClosed_le (hf.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hh : IsClosed (hitSet C u R f M) := hbound.inter hroot
  apply (isCompact_univ.prod (isCompact_Icc (a := 0) (b := M))).of_isClosed_subset hh
  intro p hp
  exact ⟨mem_univ _, le_trans (h0 _) hp.1.1, hp.1.2⟩

end Hits

end Tame.Ray

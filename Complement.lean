module

/- Adapted to Lean 4.28 by extracting the knot-complement argument from
Tomás Correia, Toolbloxindex/solved-problems, v0.0.202612030029,
results/mo-202487/proof.lean (Apache-2.0). Changed imports, definitions and proofs. -/
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Algebra.Polynomial.Roots
public import Tame.TriangleTest

@[expose] public section
open Real Set
namespace MO202487
set_option maxHeartbeats 1500000
def hopf₁ : Set (Fin 3 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0}
-- The trefoil is parametrized by inverse stereographic projection.
noncomputable def den (s : ℝ) : ℝ := 5 - 4 * cos (3*s)
noncomputable def rad (s : ℝ) : ℝ := 3 / den s
noncomputable def height (s : ℝ) : ℝ := 4 * sin (3*s) / den s
noncomputable def A (s : ℝ) : Fin 3 → ℝ :=
  ![rad s * cos (2*s), rad s * sin (2*s), height s]
noncomputable def B (t : ℝ) : Fin 3 → ℝ := ![3 + cos t, 0, sin t]

lemma den_pos (s : ℝ) : 0 < den s := by
  unfold den
  linarith [cos_le_one (3*s)]

lemma rad_pos (s : ℝ) : 0 < rad s := div_pos (by norm_num) (den_pos s)

noncomputable abbrev R3 := Fin 3 → ℝ
noncomputable abbrev S3 := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}

lemma sphere_eq (z : S3) :
    z.1.1.re^2 + z.1.1.im^2 + z.1.2.re^2 + z.1.2.im^2 = 1 := by
  have h := z.2
  simp only [Complex.normSq_apply] at h
  nlinarith only [h]

noncomputable def north : S3 := ⟨(0, 1), by simp⟩

lemma compact_s3 : CompactSpace S3 := by
  apply (isCompact_iff_compactSpace (s := {z : ℂ × ℂ | Complex.normSq z.1 + Complex.normSq z.2 = 1})).mp
  apply (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · rintro ⟨u, v⟩ h
    change Complex.normSq u + Complex.normSq v = 1 at h
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨by nlinarith [norm_nonneg u, sq_nonneg ‖v‖],
      by nlinarith [norm_nonneg v, sq_nonneg ‖u‖]⟩

instance : CompactSpace S3 := compact_s3

noncomputable def ssum (p : R3) : ℝ := p 0^2 + p 1^2 + p 2^2

lemma sden_pos (p : R3) : 0 < ssum p + 1 := by unfold ssum; positivity

noncomputable def stereo (p : R3) : S3 :=
  ⟨(⟨2*p 0/(ssum p+1), 2*p 1/(ssum p+1)⟩,
    ⟨(ssum p-1)/(ssum p+1), 2*p 2/(ssum p+1)⟩), by
    simp only [Complex.normSq_apply]
    field_simp [(sden_pos p).ne']
    unfold ssum
    ring⟩

lemma stereo_ne_north (p : R3) : stereo p ≠ north := by
  intro h
  have e := congrArg (fun z : S3 => z.1.2.re) h
  change (ssum p-1)/(ssum p+1) = 1 at e
  field_simp [(sden_pos p).ne'] at e
  linarith

lemma stereo_cont : Continuous stereo := by
  apply Continuous.subtype_mk
  have hc : Continuous ssum := by unfold ssum; fun_prop
  have hh (f : R3 → ℝ) (hf : Continuous f) : Continuous (fun p => f p / (ssum p+1)) :=
    hf.div (by fun_prop) (fun p => (sden_pos p).ne')
  have hmk (f g : R3 → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p => (⟨f p, g p⟩ : ℂ)) := by
    have e : (fun p => (⟨f p, g p⟩ : ℂ)) = fun p => (f p : ℂ) + (g p : ℂ) * Complex.I := by
      funext p
      exact (Complex.re_add_im (⟨f p,g p⟩ : ℂ)).symm
    rw [e]
    fun_prop
  exact (hmk _ _ (hh _ (by fun_prop)) (hh _ (by fun_prop))).prodMk
    (hmk _ _ (hh _ (by fun_prop)) (hh _ (by fun_prop)))

noncomputable def back (z : S3) : R3 :=
  ![z.1.1.re / (1-z.1.2.re), z.1.1.im / (1-z.1.2.re), z.1.2.im / (1-z.1.2.re)]

lemma sden_back {z : S3} (hz : z ≠ north) : 1 - z.1.2.re ≠ 0 := by
  intro h
  have hr : z.1.2.re = 1 := by linarith
  have e := sphere_eq z
  rw [hr] at e
  have e₁ : z.1.1.re = 0 := by nlinarith [sq_nonneg z.1.1.im, sq_nonneg z.1.2.im]
  have e₂ : z.1.1.im = 0 := by nlinarith [sq_nonneg z.1.1.re, sq_nonneg z.1.2.im]
  have e₃ : z.1.2.im = 0 := by nlinarith [sq_nonneg z.1.1.re, sq_nonneg z.1.1.im]
  apply hz
  apply Subtype.ext
  exact Prod.ext (Complex.ext e₁ e₂) (Complex.ext hr e₃)

lemma back_stereo (p : R3) : back (stereo p) = p := by
  have hd : 1 - (ssum p - 1)/(ssum p+1) = 2/(ssum p+1) := by
    field_simp [(sden_pos p).ne']
    <;> ring
  funext i
  fin_cases i <;> simp [stereo, back, hd] <;> field_simp [(sden_pos p).ne'] <;> ring

lemma stereo_back {z : S3} (hz : z ≠ north) : stereo (back z) = z := by
  have hd := sden_back hz
  have eq := sphere_eq z
  have hss : ssum (back z) = (1 + z.1.2.re)/(1-z.1.2.re) := by
    simp [ssum, back]
    field_simp [hd]
    linear_combination eq
  have hsum : ssum (back z)+1 = 2/(1-z.1.2.re) := by
    rw [hss]
    field_simp [hd]
    <;> ring
  apply Subtype.ext
  apply Prod.ext <;> apply Complex.ext
  · change 2 * back z 0 / (ssum (back z)+1) = _
    rw [hsum]
    simp [back, hd]
    field_simp [hd]
  · change 2 * back z 1 / (ssum (back z)+1) = _
    rw [hsum]
    simp [back, hd]
    field_simp [hd]
  · change (ssum (back z)-1)/(ssum (back z)+1) = _
    rw [hsum, hss]
    field_simp [hd]
    <;> ring
  · change 2 * back z 2 / (ssum (back z)+1) = _
    rw [hsum]
    simp [back, hd]
    field_simp [hd]

noncomputable def stereoOpen : R3 ≃ₜ {z : S3 // z ≠ north} where
  toFun p := ⟨stereo p, stereo_ne_north p⟩
  invFun z := back z.1
  left_inv := back_stereo
  right_inv z := Subtype.ext (stereo_back z.2)
  continuous_toFun := stereo_cont.subtype_mk _
  continuous_invFun := by
    apply continuous_pi_iff.mpr
    intro i
    have hc : Continuous (fun z : {z : S3 // z ≠ north} => (z.1 : ℂ × ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have denC := (continuous_const (y := (1:ℝ))).sub (Complex.continuous_re.comp hc.snd)
    fin_cases i <;> simp [back] <;>
      exact Continuous.div (by fun_prop) denC (fun z => sden_back z.2)

noncomputable def stereoAll : OnePoint R3 ≃ₜ S3 := by
  apply OnePoint.equivOfIsEmbeddingOfRangeEq north stereo
  · exact Topology.IsEmbedding.subtypeVal.comp stereoOpen.isEmbedding
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact stereo_ne_north p
    · intro hz
      exact ⟨back z, stereo_back hz⟩

lemma stereoAll_some (p : R3) : stereoAll (p : OnePoint R3) = stereo p := by
  apply OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe

lemma stereoAll_infty : stereoAll OnePoint.infty = north := by
  apply OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty

noncomputable def phase (s : ℝ) : ℂ := Complex.exp ((s:ℂ)*Complex.I)

lemma phase_re (s : ℝ) : (phase s).re = cos s := by
  simp [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma phase_im (s : ℝ) : (phase s).im = sin s := by
  simp [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma phase_norm (s : ℝ) : Complex.normSq (phase s) = 1 := by
  rw [Complex.normSq_apply, phase_re, phase_im]
  nlinarith [sin_sq_add_cos_sq s]

lemma phase_pow (s : ℝ) (n : ℕ) : phase s ^ n = phase ((n:ℝ)*s) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

noncomputable def trefoil (s : ℝ) : S3 := ⟨((3/5:ℂ)*phase (2*s), (4/5:ℂ)*phase (3*s)), by
  rw [Complex.normSq_mul, Complex.normSq_mul, phase_norm, phase_norm]
  norm_num [Complex.normSq_div, Complex.normSq_ofNat]⟩

lemma trefoil_ne_north (s : ℝ) : trefoil s ≠ north := by
  intro h
  have e := congrArg (fun z : S3 => Complex.normSq z.1.1) h
  change Complex.normSq ((3/5:ℂ)*phase (2*s)) = Complex.normSq 0 at e
  rw [Complex.normSq_mul, phase_norm] at e
  norm_num [Complex.normSq_div, Complex.normSq_ofNat] at e

lemma stereo_trefoil (s : ℝ) : stereo (A s) = trefoil s := by
  have h3r : (3/5:ℂ).re = 3/5 := by norm_num [Complex.div_re]
  have h3i : (3/5:ℂ).im = 0 := by norm_num [Complex.div_im]
  have h4r : (4/5:ℂ).re = 4/5 := by norm_num [Complex.div_re]
  have h4i : (4/5:ℂ).im = 0 := by norm_num [Complex.div_im]
  have h : back (trefoil s) = A s := by
    funext i
    fin_cases i <;> simp [back, trefoil, h3r, h3i, h4r, h4i, A, den, rad, height,
      phase_re, phase_im, Complex.mul_re, Complex.mul_im] <;>
      have hd : 5 - 4*cos (3*s) ≠ 0 := (den_pos s).ne' <;>
      field_simp [hd] <;> ring
  rw [← h, stereo_back (trefoil_ne_north s)]

noncomputable def discFree : Set (ℂ × ℂ) :=
  {z | ((5/3:ℂ)*z.1)^3 ≠ ((5/4:ℂ)*z.2)^2}
noncomputable def knotBase : Set (ℂ × ℂ) :=
  {z | Complex.normSq z.1 + Complex.normSq z.2 = 1} ∩ discFree

lemma trefoil_range :
    range trefoil = {z : S3 | z.1 ∉ discFree} := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    change ¬ ((5/3:ℂ)*((3/5:ℂ)*phase (2*s)))^3 ≠
      ((5/4:ℂ)*((4/5:ℂ)*phase (3*s)))^2
    push_neg
    have e₁ (x : ℂ) : (5/3:ℂ)*((3/5:ℂ)*x) = x := by ring
    have e₂ (x : ℂ) : (5/4:ℂ)*((4/5:ℂ)*x) = x := by ring
    rw [e₁, e₂, phase_pow, phase_pow]
    congr 1
    push_cast
    ring
  · intro hz
    let u : ℂ := (5/3:ℂ)*z.1.1
    let v : ℂ := (5/4:ℂ)*z.1.2
    have hu : (3/5:ℂ)*u = z.1.1 := by dsimp [u]; ring
    have hv : (4/5:ℂ)*v = z.1.2 := by dsimp [v]; ring
    have hpow : u^3 = v^2 := not_ne_iff.mp hz
    have hab := congrArg norm hpow
    simp only [norm_pow] at hab
    have hsp := z.2
    rw [← hu, ← hv, Complex.normSq_mul (3/5:ℂ) u, Complex.normSq_mul (4/5:ℂ) v,
      Complex.normSq_eq_norm_sq u, Complex.normSq_eq_norm_sq v] at hsp
    norm_num [Complex.normSq_div, Complex.normSq_ofNat] at hsp
    have hn : ‖u‖ = 1 := by
      rcases lt_trichotomy ‖u‖ 1 with h | h | h
      · have hsq : ‖u‖^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖u‖)]
        have hle : ‖u‖^3 ≤ ‖u‖^2 := by nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sub_nonneg.mpr h.le)]
        linarith
      · exact h
      · have hsq : 1 < ‖u‖^2 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖u‖)]
        have hle : ‖u‖^2 ≤ ‖u‖^3 := by nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sub_nonneg.mpr h.le)]
        linarith
    have hnv : ‖v‖ = 1 := by
      rw [hn] at hab
      norm_num at hab
      rcases sq_eq_one_iff.mp hab.symm with h | h
      · exact h
      · linarith [norm_nonneg v]
    have hne : u ≠ 0 := by
      intro h
      simp [h] at hn
    let w : Circle := ⟨v/u, by
      change v/u ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div, hn, hnv, div_one]⟩
    let s := Complex.arg w
    have hs : Circle.exp s = w := Circle.exp_arg w
    have hw : phase s = v/u := by simpa [phase, Circle.coe_exp] using congrArg (fun z : Circle => (z:ℂ)) hs
    have h2 : phase (2*s) = u := by
      rw [← show phase s ^ 2 = phase (2*s) from by simpa using phase_pow s 2, hw]
      field_simp [hne]
      linear_combination -hpow
    have h3 : phase (3*s) = v := by
      rw [← show phase s ^ 3 = phase (3*s) from by simpa using phase_pow s 3, hw]
      field_simp [hne]
      linear_combination -v*hpow
    exact ⟨s, Subtype.ext (Prod.ext (by simpa only [trefoil, h2] using hu)
      (by simpa only [trefoil, h3] using hv))⟩

-- The fibres of this map are the roots of a cubic determined by the two coordinates.
noncomputable def cubic (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, (2/5:ℂ) * (5*p.1*p.2 - p.2^3))

lemma cubic_cont : Continuous cubic := by unfold cubic; fun_prop

lemma cubic_proper : IsProperMap cubic := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cubic_cont, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  apply (isCompact_closedBall (0 : ℂ × ℂ) (1+8*max R 0)).of_isClosed_subset
    (hK.isClosed.preimage cubic_cont)
  rintro ⟨u,w⟩ hp
  have hb := hR hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hb
  have hu : ‖u‖ ≤ R := hb.1
  have hv := hb.2
  change ‖(2/5:ℂ)*(5*u*w - w^3)‖ ≤ R at hv
  have hnorm (x : ℝ) : ‖(x : ℂ)‖ = |x| := by simp
  have h25 : ‖(2/5:ℂ)‖ = 2/5 := by
    rw [show (2/5:ℂ) = ((2/5:ℝ):ℂ) by norm_num, hnorm]
    norm_num
  have h5 : ‖(5:ℂ)‖ = 5 := by norm_num
  rw [norm_mul, h25] at hv
  have hi := norm_sub_le (5*u*w) (5*u*w - w^3)
  rw [sub_sub_cancel, norm_pow, norm_mul, norm_mul, h5] at hi
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hR0 : R ≤ max R 0 := le_max_left _ _
  have hn : 0 ≤ max R 0 := le_max_right _ _
  refine ⟨by dsimp; linarith, ?_⟩
  by_contra! h
  change 1 + 8*max R 0 < ‖w‖ at h
  have he : ‖u‖ ≤ max R 0 := hu.trans hR0
  have hge : 1 ≤ ‖w‖ := by linarith
  have hs : ‖w‖^2 ≥ ‖w‖ := by nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hge)]
  have hstep : ‖w‖^3 ≥ ‖w‖^2 := by
    nlinarith [mul_nonneg (sq_nonneg ‖w‖) (sub_nonneg.mpr hge)]
  have hmul := mul_lt_mul_of_pos_right h (lt_of_lt_of_le zero_lt_one hge)
  have hmul' := mul_nonneg (sub_nonneg.mpr he) (norm_nonneg w)
  have hv' := mul_nonneg hn (sub_nonneg.mpr hge)
  nlinarith

lemma cubic_finite (z : ℂ × ℂ) : (cubic ⁻¹' {z}).Finite := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ 3 -
    Polynomial.C (5*z.1)*Polynomial.X + Polynomial.C ((5/2:ℂ)*z.2)
  have hc : p.coeff 3 = 1 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hc
  apply ((Polynomial.finite_setOf_isRoot hp).image (fun w => (z.1,w))).subset
  rintro ⟨u,w⟩ hz
  change cubic (u,w) = z at hz
  have h₁ : u = z.1 := congrArg Prod.fst hz
  subst u
  refine ⟨w, ?_, rfl⟩
  change p.eval w = 0
  simp [p]
  have h₂ : (2/5:ℂ)*(5*z.1*w - w^3) = z.2 := congrArg Prod.snd hz
  linear_combination -(5/2:ℂ)*h₂

lemma cubic_local : IsLocalHomeomorphOn cubic (cubic ⁻¹' discFree) := by
  intro p hp
  let a := (2:ℂ)*p.2
  let b := (2/5:ℂ)*(5*p.1 - 3*p.2^2)
  have hb : b ≠ 0 := by
    intro h
    have hu : p.1 = (3/5:ℂ)*p.2^2 := by
      dsimp [b] at h
      linear_combination (1/2:ℂ)*h
    apply hp
    change ((5/3:ℂ)*p.1)^3 = ((5/4:ℂ)*((2/5:ℂ)*(5*p.1*p.2 - p.2^3)))^2
    rw [hu]
    ring
  let d : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun q => (q.1, a*q.1 + b*q.2)
      invFun := fun q => (q.1, (q.2-a*q.1)/b)
      left_inv := fun q => Prod.ext rfl (by dsimp; field_simp [hb]; ring)
      right_inv := fun q => Prod.ext rfl (by dsimp; field_simp [hb]; ring)
      map_add' := fun q r => Prod.ext rfl (by simp; ring)
      map_smul' := fun c q => Prod.ext rfl (by simp; ring) }
  let e := d.toContinuousLinearEquiv
  have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt (x := p)
  have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt (x := p)
  have hd : HasStrictFDerivAt cubic (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
    apply (h₁.prodMk ((((h₁.const_mul 5).mul h₂).sub (h₂.pow 3)).const_mul (2/5))).congr_fderiv
    apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · rfl
    · change _ = a*q.1 + b*q.2
      simp [a, b, smul_eq_mul]
      ring
  exact ⟨hd.toOpenPartialHomeomorph cubic, hd.mem_toOpenPartialHomeomorph_source,
    hd.toOpenPartialHomeomorph_coe.symm⟩

noncomputable abbrev Knot := knotBase
noncomputable abbrev Roots := cubic ⁻¹' knotBase
noncomputable def rootCover : Roots → Knot := knotBase.restrictPreimage cubic

lemma root_covering : IsCoveringMap rootCover := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply (cubic_proper.isClosedMap.isCoveringMapOn_of_openPartialHomeomorph
    (s := discFree) (fun z _ => cubic_finite z) (fun z hz => by
      obtain ⟨e,mem,eq⟩ := cubic_local z hz
      exact ⟨e,mem,eq⟩)).mono
  exact inter_subset_right

open scoped unitInterval

lemma phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_cont : Continuous phase := by unfold phase; fun_prop

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_pi : phase π = -1 := by
  apply Complex.ext <;> simp [phase_re, phase_im]

lemma phase_two_pi : phase (2*π) = 1 := by
  apply Complex.ext <;> simp [phase_re, phase_im]

noncomputable def axisA (s : ℝ) : Knot :=
  ⟨(phase s, 0), by
    refine ⟨by simp [phase_norm], ?_⟩
    change ((5/3:ℂ)*phase s)^3 ≠ ((5/4:ℂ)*0)^2
    simpa [phase]⟩

noncomputable def axisB (s : ℝ) : Knot :=
  ⟨(0, Complex.I * phase s), by
    refine ⟨by simp [Complex.normSq_mul, phase_norm], ?_⟩
    change ((5/3:ℂ)*0)^3 ≠ ((5/4:ℂ)*(Complex.I*phase s))^2
    simp only [mul_zero, zero_pow (by decide : 3 ≠ 0)]
    exact (pow_ne_zero _ (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero
      (Complex.exp_ne_zero _)))).symm⟩

noncomputable def loopA : Path (axisA 0) (axisA 0) where
  toFun t := axisA (2*π*(t:ℝ))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have := phase_cont
    fun_prop
  source' := by simp
  target' := by apply Subtype.ext; simp [axisA, phase_zero, phase_two_pi]

noncomputable def loopB : Path (axisB 0) (axisB 0) where
  toFun t := axisB (2*π*(t:ℝ))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have := phase_cont
    fun_prop
  source' := by simp
  target' := by apply Subtype.ext; simp [axisB, phase_zero, phase_two_pi]

noncomputable def connector : Path (axisB 0) (axisA 0) where
  toFun t :=
    let x := π/2*(t:ℝ)
    ⟨((sin x : ℂ), Complex.I*(cos x : ℂ)), by
      have hx : x ∈ Icc 0 (π/2) := ⟨mul_nonneg (by positivity) t.2.1,
        mul_le_of_le_one_right (by positivity) t.2.2⟩
      have hs := sin_nonneg_of_mem_Icc (show x ∈ Icc 0 π from ⟨hx.1, by linarith [hx.2, pi_pos]⟩)
      have hcircle := sin_sq_add_cos_sq x
      set s := sin x
      set c := cos x
      refine ⟨?_, ?_⟩
      · change Complex.normSq (s : ℂ) + Complex.normSq (Complex.I*(c:ℂ)) = 1
        rw [Complex.normSq_mul]
        simpa [Complex.normSq_ofReal, pow_two] using hcircle
      · intro h
        have hr := congrArg Complex.re h
        change (((5/3:ℂ)*(s:ℂ))^3).re = (((5/4:ℂ)*(Complex.I*(c:ℂ)))^2).re at hr
        have h₁ : (((5/3:ℂ)*(s:ℂ))^3).re = (5/3*s)^3 := by
          norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
          <;> ring
        have h₂ : (((5/4:ℂ)*(Complex.I*(c:ℂ)))^2).re = -(5/4*c)^2 := by
          norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
          <;> ring
        rw [h₁, h₂] at hr
        have hnon := pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5/3) hs) 3
        have hzero : (5/4*c)^2 = 0 := by nlinarith [sq_nonneg (5/4*c)]
        have hcos : c = 0 := by
          by_contra hn
          exact (pow_ne_zero 2 (mul_ne_zero (by norm_num) hn)) hzero
        have hsin : s = 0 := by
          by_contra hn
          have he : (5/3*s)^3 = 0 := by simpa [hcos] using hr
          exact (pow_ne_zero 3 (mul_ne_zero (by norm_num) hn)) he
        simp [hsin, hcos] at hcircle⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp [axisB, phase_zero]
  target' := by apply Subtype.ext; simp [axisA, phase_zero]

noncomputable abbrev Fib (x : Knot) := rootCover ⁻¹' {x}

noncomputable def monoPath {x y : Knot} (p : Path x y) : Fib x → Fib y :=
  root_covering.monodromy (Path.Homotopic.Quotient.mk p)

lemma fibres_eq {x : Knot} (e f : Fib x) (h : e.1.1.2 = f.1.1.2) : e = f := by
  have he : cubic e.1.1 = x.1 := congrArg Subtype.val e.2
  have hf : cubic f.1.1 = x.1 := congrArg Subtype.val f.2
  have hfst := congrArg (fun z : ℂ × ℂ => z.1) (he.trans hf.symm)
  change e.1.1.1 = f.1.1.1 at hfst
  exact Subtype.ext (Subtype.ext (Prod.ext hfst h))

lemma mono_formula {x y : Knot} (p : Path x y) (e : Fib x)
    (w : ↑unitInterval → ℂ) (hc : Continuous w)
    (hw : ∀ t, cubic ((p t).1.1, w t) = (p t).1)
    (h0 : w 0 = e.1.1.2) : (monoPath p e).1.1.2 = w 1 := by
  have hp : Continuous (fun t => (p t).1.1) :=
    (continuous_fst.comp continuous_subtype_val).comp p.continuous
  have hmem (t : ↑unitInterval) : ((p t).1.1, w t) ∈ Roots := by
    change cubic ((p t).1.1, w t) ∈ knotBase
    rw [hw]
    exact (p t).2
  let G : C(↑unitInterval, Roots) := ⟨fun t => ⟨((p t).1.1, w t), hmem t⟩,
    Continuous.subtype_mk (hp.prodMk hc) hmem⟩
  have hg (t : ↑unitInterval) : rootCover (G t) = p t := Subtype.ext (hw t)
  have he : rootCover e.1 = x := e.2
  have hg0 : G 0 = e.1 := by
    apply Subtype.ext
    apply Prod.ext
    · have h := congrArg (fun z : Knot => z.1.1) he
      change e.1.1.1 = x.1.1 at h
      change (p 0).1.1 = e.1.1.1
      rw [p.source]
      exact h.symm
    · exact h0
  have hpath : G = root_covering.liftPath p.toContinuousMap e.1
      (p.source.trans he.symm) := (root_covering.eq_liftPath_iff' _).mpr
    ⟨funext hg, hg0⟩
  change (root_covering.liftPath p.toContinuousMap e.1 (p.source.trans he.symm) 1).1.2 = w 1
  rw [← hpath]
  rfl

lemma loopA_mono (e : Fib (axisA 0)) :
    (monoPath loopA e).1.1.2 = -e.1.1.2 := by
  let w := e.1.1.2
  have he : cubic e.1.1 = (axisA 0).1 := congrArg Subtype.val e.2
  have hx : e.1.1.1 = 1 := by simpa [axisA, phase_zero, cubic] using congrArg Prod.fst he
  have hw : w^3 = 5*w := by
    have h := congrArg Prod.snd he
    change (2/5:ℂ)*(5*e.1.1.1*w-w^3)=0 at h
    rw [hx] at h
    linear_combination -(5/2:ℂ)*h
  have f := mono_formula loopA e (fun t => w*phase (π*(t:ℝ))) (by have := phase_cont; fun_prop)
    (by
      intro t
      change cubic (phase (2*π*(t:ℝ)), w*phase (π*(t:ℝ))) = (phase (2*π*(t:ℝ)), 0)
      apply Prod.ext
      · rfl
      dsimp [cubic]
      have h : phase (π*(t:ℝ))^3 = phase (2*π*(t:ℝ))*phase (π*(t:ℝ)) := by
        rw [phase_pow, ← phase_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, hw, h]
      ring)
    (by simp [phase_zero, w])
  simpa [phase_pi, w] using f

lemma loopB_mono_ne (e : Fib (axisB 0)) : monoPath loopB e ≠ e := by
  let w := e.1.1.2
  have he : cubic e.1.1 = (axisB 0).1 := congrArg Subtype.val e.2
  have hx : e.1.1.1 = 0 := congrArg Prod.fst he
  have hw : w^3 = -(5/2:ℂ)*Complex.I := by
    have h := congrArg Prod.snd he
    change (2/5:ℂ)*(5*e.1.1.1*w-w^3)=Complex.I * phase 0 at h
    rw [hx, phase_zero] at h
    linear_combination -(5/2:ℂ)*h
  have hne : w ≠ 0 := by
    intro h
    simp [h, Complex.I_ne_zero] at hw
  have f := mono_formula loopB e (fun t => w*phase ((2*π/3)*(t:ℝ))) (by have := phase_cont; fun_prop)
    (by
      intro t
      change cubic (0, w*phase ((2*π/3)*(t:ℝ))) = (0, Complex.I*phase (2*π*(t:ℝ)))
      apply Prod.ext
      · rfl
      dsimp [cubic]
      have h : phase ((2*π/3)*(t:ℝ))^3 = phase (2*π*(t:ℝ)) := by
        rw [phase_pow]
        congr 1
        push_cast
        ring
      rw [mul_pow, hw, h]
      ring)
    (by simp [phase_zero, w])
  intro h
  rw [h] at f
  change w = w*phase ((2*π/3)*1) at f
  rw [mul_one] at f
  have hphase : phase (2*π/3) = 1 := mul_left_cancel₀ hne (by simpa only [mul_one] using f.symm)
  have hc : cos (2*π/3) = 1 := by simpa [phase_re] using congrArg Complex.re hphase
  have h0 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hc
  linarith [pi_pos]

noncomputable abbrev StdComp := {z : S3 // z.1.2 ≠ 0}

noncomputable def stdCoords (z : StdComp) : ℂ × Circle :=
  (z.1.1.1 / (‖z.1.1.2‖ : ℝ), ⟨z.1.1.2 / (‖z.1.1.2‖ : ℝ), by
    change z.1.1.2 / (‖z.1.1.2‖ : ℝ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.2)]⟩)

noncomputable def stdSize (u : ℂ) : ℝ := √(1+‖u‖^2)

lemma stdSize_pos (u : ℂ) : 0 < stdSize u := sqrt_pos.2 (by positivity)

noncomputable def stdBack (z : ℂ × Circle) : StdComp :=
  ⟨⟨(z.1 / (stdSize z.1 : ℝ), (z.2:ℂ) / (stdSize z.1 : ℝ)), by
    rw [Complex.normSq_div, Complex.normSq_div,
      Complex.normSq_eq_norm_sq z.1, Complex.normSq_eq_norm_sq (z.2:ℂ), Circle.norm_coe]
    have h : Complex.normSq (stdSize z.1 : ℂ) = 1+‖z.1‖^2 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (stdSize_pos _).le]
      exact sq_sqrt (by positivity)
    rw [h]
    field_simp
    <;> ring⟩, div_ne_zero (by
      intro h
      simpa [h] using Circle.norm_coe z.2) (by exact_mod_cast (stdSize_pos _).ne')⟩

lemma stdCoords_cont : Continuous stdCoords := by
  have hc : Continuous (fun z : StdComp => (z.1 : ℂ × ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply Continuous.prodMk
  · exact Continuous.div (hc.fst) (by fun_prop) (fun z => by
      exact_mod_cast norm_ne_zero_iff.mpr z.2)
  · apply Continuous.subtype_mk
    exact Continuous.div (hc.snd) (by fun_prop) (fun z => by
      exact_mod_cast norm_ne_zero_iff.mpr z.2)

lemma stdBack_cont : Continuous stdBack := by
  have hs : Continuous stdSize := by unfold stdSize; fun_prop
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact Continuous.div continuous_fst (by fun_prop) (fun z => by exact_mod_cast (stdSize_pos z.1).ne')
  · exact Continuous.div (continuous_subtype_val.comp continuous_snd) (by fun_prop) (fun z =>
      by exact_mod_cast (stdSize_pos z.1).ne')

lemma stdBack_coords (z : StdComp) : stdBack (stdCoords z) = z := by
  let u := z.1.1.1
  let v := z.1.1.2
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
  have h : ‖u‖^2+‖v‖^2=1 := by simpa only [Complex.normSq_eq_norm_sq] using z.1.2
  have e : stdSize (u / (‖v‖:ℝ)) = 1 / ‖v‖ := by
    unfold stdSize
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
    have he : 1 + (‖u‖/‖v‖)^2 = (1/‖v‖)^2 := by
      field_simp [hnv]
      linarith
    rw [he, sqrt_sq (by positivity)]
  have he (w : ℂ) : (w / (‖v‖:ℝ)) / (stdSize (u / (‖v‖:ℝ)) : ℝ) = w := by
    rw [e]
    push_cast
    field_simp [show (‖v‖:ℂ) ≠ 0 by exact_mod_cast hnv]
  exact Subtype.ext (Subtype.ext (Prod.ext (he u) (he v)))

noncomputable def stdCombine (b p q : StdComp) : StdComp :=
  stdBack ((stdCoords p).1 + (stdCoords q).1 - (stdCoords b).1,
    (stdCoords p).2 * (stdCoords q).2 / (stdCoords b).2)

lemma stdCombine_comm (b p q : StdComp) : stdCombine b p q = stdCombine b q p := by
  unfold stdCombine
  rw [add_comm (stdCoords p).1, mul_comm (stdCoords p).2]

lemma stdCombine_left (b q : StdComp) : stdCombine b b q = q := by
  unfold stdCombine
  rw [add_comm (stdCoords b).1, add_sub_cancel_right,
    mul_comm (stdCoords b).2, mul_div_cancel_right]
  exact stdBack_coords q

lemma stdCombine_right (b p : StdComp) : stdCombine b p b = p := by
  rw [stdCombine_comm, stdCombine_left]

lemma stdCombine_cont (b : StdComp) :
    Continuous (fun p : StdComp × StdComp => stdCombine b p.1 p.2) := by
  unfold stdCombine
  have hp : Continuous (fun p : StdComp × StdComp => stdCoords p.1) :=
    stdCoords_cont.comp continuous_fst
  have hq : Continuous (fun p : StdComp × StdComp => stdCoords p.2) :=
    stdCoords_cont.comp continuous_snd
  simp only [div_eq_mul_inv]
  exact stdBack_cont.comp (((hp.fst.add hq.fst).sub continuous_const).prodMk
    ((hp.snd.mul hq.snd).mul continuous_const))

section
variable {W : Type} [TopologicalSpace W] {b : W}
variable (op : W → W → W)
variable (hc : Continuous (Function.uncurry op))
variable (hl : ∀ x, op b x = x) (hr : ∀ x, op x b = x)

noncomputable def combinedPath (p q : Path b b) : Path b b where
  toFun t := op (p t) (q t)
  continuous_toFun := hc.comp (p.continuous.prodMk q.continuous)
  source' := by simp [hl]
  target' := by simp [hl]

include hr in
noncomputable def delayedHomotopy (p q : Path b b) :
    (p.trans q).Homotopy (combinedPath op hc hl p q) where
  toFun z := op (Path.Homotopy.transRefl p z) (Path.Homotopy.reflTrans q z)
  continuous_toFun := hc.comp ((Path.Homotopy.transRefl p).continuous.prodMk
    (Path.Homotopy.reflTrans q).continuous)
  map_zero_left t := by
    refine Eq.trans (congrArg₂ op ((Path.Homotopy.transRefl p).map_zero_left t)
      ((Path.Homotopy.reflTrans q).map_zero_left t)) ?_
    change op ((p.trans (Path.refl b)) t) (((Path.refl b).trans q) t) = (p.trans q) t
    simp only [Path.trans_apply]
    split <;> simp [hl,hr]
  map_one_left t := by
    exact congrArg₂ op ((Path.Homotopy.transRefl p).map_one_left t)
      ((Path.Homotopy.reflTrans q).map_one_left t)
  prop' t s hs := by
    change s ∈ ({0, 1} : Set ↑unitInterval) at hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> simp [hl]

include hc hl hr in
lemma paths_commute (hcomm : ∀ x y, op x y = op y x) (p q : Path b b) :
    Path.Homotopic (p.trans q) (q.trans p) := by
  have e : combinedPath op hc hl p q = combinedPath op hc hl q p :=
    Path.ext (funext fun t => hcomm (p t) (q t))
  exact ⟨(delayedHomotopy op hc hl hr p q).trans
    ((delayedHomotopy op hc hl hr q p).cast rfl e.symm).symm⟩

end

lemma std_commuting {b : StdComp} (p q : Path b b) :
    Path.Homotopic (p.trans q) (q.trans p) :=
  paths_commute (stdCombine b) (stdCombine_cont b) (stdCombine_left b) (stdCombine_right b)
    (stdCombine_comm b) p q

lemma commuting_of_homeo {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    (h : W ≃ₜ Z) (hc : ∀ {b : Z} (p q : Path b b), Path.Homotopic (p.trans q) (q.trans p))
    {b : W} (p q : Path b b) : Path.Homotopic (p.trans q) (q.trans p) := by
  obtain ⟨H⟩ := hc (p.map h.continuous) (q.map h.continuous)
  rw [← Path.map_trans, ← Path.map_trans] at H
  let f : C(Z, W) := ⟨h.symm, h.continuous_symm⟩
  have he : b = h.symm (h b) := (h.symm_apply_apply b).symm
  have hp (r : Path b b) :
      ((r.map h.continuous).map f.continuous).cast he he = r := by
    apply Path.ext
    funext t
    exact h.symm_apply_apply (r t)
  exact ⟨((H.map f).pathCast he he).cast (hp (p.trans q)) (hp (q.trans p))⟩

lemma mono_concat {x y z : Knot} (p : Path x y) (q : Path y z) (e : Fib x) :
    monoPath (p.trans q) e = monoPath q (monoPath p e) := by
  unfold monoPath
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]

lemma mono_back {x y : Knot} (p : Path x y) (e : Fib x) :
    monoPath p.symm (monoPath p e) = e := by
  rw [← mono_concat]
  unfold monoPath
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, IsCoveringMap.monodromy_refl]
  rfl

lemma knot_noncommuting :
    ∃ (p q : Path (axisB 0) (axisB 0)), ¬ Path.Homotopic (p.trans q) (q.trans p) := by
  let p := connector.trans (loopA.trans connector.symm)
  refine ⟨p, loopB, ?_⟩
  let eA : Fib (axisA 0) :=
    ⟨⟨(1,0), by
      have h : cubic (1,0) = (axisA 0).1 := by simp [cubic, axisA, phase_zero]
      change cubic (1,0) ∈ knotBase
      rw [h]
      exact (axisA 0).2⟩, by apply Subtype.ext; simp [rootCover, cubic, axisA, phase_zero]⟩
  have heA : eA.1.1.2 = 0 := rfl
  have hbij := root_covering.monodromy_bijective (Path.Homotopic.Quotient.mk connector)
  obtain ⟨e, he⟩ := hbij.2 eA
  change monoPath connector e = eA at he
  have hfix (f : Fib (axisB 0)) : monoPath p f = f ↔ (monoPath connector f).1.1.2 = 0 := by
    have hi := root_covering.monodromy_bijective (Path.Homotopic.Quotient.mk connector.symm)
    have hback := mono_back connector f
    change monoPath connector.symm (monoPath connector f) = f at hback
    have hpre :
        monoPath loopA (monoPath connector f) = monoPath connector f ↔
          (monoPath connector f).1.1.2 = 0 := by
      constructor
      · intro h
        have eq := loopA_mono (monoPath connector f)
        rw [h] at eq
        linear_combination (1/2:ℂ)*eq
      · intro h
        apply fibres_eq
        rw [loopA_mono, h, neg_zero]
    unfold p
    rw [mono_concat, mono_concat]
    exact ⟨fun h => hpre.mp (hi.1 (h.trans hback.symm)),
      fun h => (congrArg (monoPath connector.symm) (hpre.mpr h)).trans hback⟩
  have hefix : monoPath p e = e := (hfix e).mpr (by rw [he, heA])
  have hunique (f : Fib (axisB 0)) (hf : monoPath p f = f) : f = e := by
    apply hbij.1
    change monoPath connector f = monoPath connector e
    apply fibres_eq
    rw [(hfix f).mp hf, he, heA]
  intro h
  have hq : Path.Homotopic.Quotient.mk (p.trans loopB) =
      Path.Homotopic.Quotient.mk (loopB.trans p) := Quotient.sound h
  have hmono : monoPath (p.trans loopB) e = monoPath (loopB.trans p) e :=
    congrArg (fun q => root_covering.monodromy q e) hq
  rw [mono_concat p loopB e, mono_concat loopB p e, hefix] at hmono
  exact loopB_mono_ne e (hunique _ hmono.symm)

lemma stereo_hopf (p : R3) : (stereo p).1.2 = 0 ↔ p ∈ hopf₁ := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    change (ssum p - 1)/(ssum p+1) = 0 at hr
    change 2*p 2/(ssum p+1) = 0 at hi
    have he := (div_eq_zero_iff.mp hr).resolve_right (sden_pos p).ne'
    have hz := (div_eq_zero_iff.mp hi).resolve_right (sden_pos p).ne'
    have hez : p 2 = 0 := by linarith
    change p 0^2+p 1^2=1 ∧ p 2=0
    exact ⟨by simpa [ssum, hez, sub_eq_zero] using he, hez⟩
  · rintro ⟨h, hz⟩
    have hs : ssum p = 1 := by simp [ssum, hz, h]
    apply Complex.ext
    · change (ssum p - 1)/(ssum p+1) = 0
      rw [hs, sub_self, zero_div]
    · change 2*p 2/(ssum p+1) = 0
      simp [hz]

lemma knot_to_mem (z : Knot) : (⟨z.1, z.2.1⟩ : S3) ∈ (range trefoil)ᶜ := by
  rw [trefoil_range]
  exact not_not_intro z.2.2

lemma knot_from_mem (z : ↑((range trefoil)ᶜ : Set S3)) : z.1.1 ∈ knotBase := by
  refine ⟨z.1.2, ?_⟩
  by_contra hn
  apply z.2
  have hh (w : S3) : w ∈ range trefoil ↔ w.1 ∉ discFree := by rw [trefoil_range]; rfl
  exact (hh z.1).mpr hn

noncomputable def knotToComp : Knot ≃ₜ ↑((range trefoil)ᶜ : Set S3) where
  toFun z := ⟨⟨z.1, z.2.1⟩, knot_to_mem z⟩
  invFun z := ⟨z.1.1, knot_from_mem z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk (fun z : Knot => z.2.1)).subtype_mk knot_to_mem
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk knot_from_mem

theorem not_homeomorphic_knot :
    ¬ ∃ e : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), e '' range A = hopf₁ := by
  rintro ⟨e, he⟩
  let H := (stereoAll.symm.trans (Homeomorph.onePointCongr e)).trans stereoAll
  have hst (p : R3) : H (stereo p) = stereo (e p) := by
    change stereoAll (Homeomorph.onePointCongr e (stereoAll.symm (stereo p))) = _
    rw [← stereoAll_some p, Homeomorph.symm_apply_apply]
    change stereoAll (OnePoint.map e (p : OnePoint R3)) = _
    rw [OnePoint.map_some, stereoAll_some]
  have himg : H '' range trefoil = {z : S3 | z.1.2 = 0} := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [← stereo_trefoil, hst]
      change (stereo (e (A s))).1.2 = 0
      exact (stereo_hopf _).mpr (he ▸ mem_image_of_mem e (mem_range_self s))
    · intro hz
      have hzn : z ≠ north := by
        intro h
        change z.1.2 = 0 at hz
        rw [h] at hz
        simpa [north] using hz
      have hp : back z ∈ hopf₁ := (stereo_hopf _).mp (by rwa [stereo_back hzn])
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := he.symm ▸ hp
      exact ⟨trefoil s, mem_range_self s, by
        rw [← stereo_trefoil, hst, hs, stereo_back hzn]⟩
  have hsets : (range trefoil)ᶜ = H ⁻¹' {z : S3 | z.1.2 ≠ 0} := by
    ext z
    change z ∉ range trefoil ↔ (H z).1.2 ≠ 0
    rw [← show H z ∈ H '' range trefoil ↔ z ∈ range trefoil from
      H.injective.mem_set_image]
    rw [himg]
    rfl
  let eqv : Knot ≃ₜ StdComp := knotToComp.trans (H.sets hsets)
  obtain ⟨p, q, hn⟩ := knot_noncommuting
  exact hn (commuting_of_homeo eqv std_commuting p q)

end MO202487

module

public import Tame.KnotRay
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-!
# From unmarked bases to a contraction

A changed ray can be extended beyond the final station by keeping its last
displacement fixed. This gives a continuous family of escaping paths,
including when a mark accumulates arbitrarily close to an unmarked base.
For the inner part of the path, scale the displacement from zero to one
while travelling to the cutoff station. This stays inside the tube.
-/
set_option maxHeartbeats 2000000

namespace Tame.Ray
open Set Metric Filter Topology
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}

def lastStation := diam (range K.curve) + 2

def Tube (ρ : ℝ) := {x : Space | ∃ y ∈ range K.curve, dist x y < 2 * ρ}

def outside (R : Base τ → ℝ → Space) (z : Base τ) (r : ℝ) :=
  let u := min r (lastStation K)
  secant K z r + (R z u - secant K z u)

def inside (R : Base τ → ℝ → Space) (f : Base τ → ℝ) (z : Base τ) (s : Time) :=
  let r := s.val * f z
  secant K z r + s.val • (R z r - secant K z r)

theorem outside_eq (z : Base τ) {r : ℝ} (hr : r ≤ lastStation K) :
    outside K R z r = R z r := by
  simp only [outside,min_eq_left hr]
  abel

theorem outside_close (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K),
    dist (R z t) (secant K z t) ≤ σ) (z : Base τ) {r : ℝ} (hr : 0 ≤ r) :
    dist (outside K R z r) (secant K z r) ≤ σ := by
  let u := min r (lastStation K)
  have hM : 0 ≤ lastStation K := add_nonneg diam_nonneg (by norm_num)
  have h := hclose z u ⟨le_min hr hM, min_le_right _ _⟩
  simpa only [outside, u, dist_eq_norm, add_sub_cancel_left] using h

theorem outside_bound (m : Margins K ρ τ σ)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (z : Base τ) {r : ℝ} (hr : 0 ≤ r) {y : Space} (hy : y ∈ range K.curve) :
    r ≤ σ + dist (outside K R z r) y + diam (range K.curve) := by
  have h := dist_triangle (secant K z r) (outside K R z r) (secant K z 0)
  rw [(secant_isometry K m.tau_pos z).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hr,
    dist_comm (secant K z r) (outside K R z r)] at h
  have hh := dist_triangle (outside K R z r) y (secant K z 0)
  have hk := dist_le_diam_of_mem (knot_compact K).isBounded hy (secant_mem K z)
  linarith [outside_close K hclose z hr]

theorem outside_avoids (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (marks : MarkData K ρ σ f R) {z : Base τ}
    (hu : z ∉ marked K (red τ) R f ∪ marked K (blue τ) R f)
    {r : ℝ} (hr : f z ≤ r) : outside K R z r ∉ range K.curve := by
  intro hit
  rcases le_or_gt r (lastStation K) with le|gt
  · rw [outside_eq K z le] at hit
    exact hu (marks.cover z r ⟨hr,le⟩ hit)
  · have h := outside_bound K m hclose z ((hf.bounds z).1.le.trans hr) hit
    rw [dist_self] at h
    unfold lastStation at gt
    linarith [m.sigma_small]

theorem inside_mem (m : Margins K ρ τ σ) (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (z : Base τ) (s : Time) : inside K R f z s ∈ Tube K ρ := by
  let r := s.val * f z
  have hr : r ∈ Icc 0 (f z) :=
    ⟨mul_nonneg s.property.1 (hf.bounds z).1.le,
      mul_le_of_le_one_left (hf.bounds z).1.le s.property.2⟩
  apply hf.tube z r hr
  have h := hclose z r ⟨hr.1,hr.2.trans (hf.bounds z).2.le⟩
  change dist (secant K z r + s.val • (R z r - secant K z r)) (secant K z r) ≤ _
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg s.property.1,← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg s.property.2).trans (h.trans m.sigma_small)

theorem inside_zero (z : Base τ) : inside K R f z 0 = second K z := by simp [inside]

theorem inside_one (z : Base τ) : inside K R f z 1 = R z (f z) := by
  simp [inside]

/-- The representatives z may jump across the identified vertical edges.
Only continuity of the geometric data on the parameter space is used. -/
structure Lifted {X : Type*} [TopologicalSpace X] (R : Base τ → ℝ → Space)
    (f : Base τ → ℝ) (z : X → Base τ) : Prop where
  cS : Continuous (fun p : X × ℝ => secant K (z p.1) p.2)
  cR : Continuous (fun p : X × ℝ => R (z p.1) p.2)
  cf : Continuous (fun x => f (z x))

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ}

theorem Lifted.inside_continuous (h : Lifted K R f z) :
    Continuous (fun p : X × Time => inside K R f (z p.1) p.2) := by
  unfold inside
  have cr : Continuous (fun p : X × Time => (p.1,p.2.val * f (z p.1))) :=
    continuous_fst.prodMk (continuous_snd.subtype_val.mul (h.cf.comp continuous_fst))
  have hs := h.cS.comp cr
  have hr := h.cR.comp cr
  have ct : Continuous (fun p : X × Time => p.2.val) := continuous_snd.subtype_val
  have hh := hs.add (ct.smul (hr.sub hs))
  convert hh using 1
  funext p
  rfl

theorem Lifted.outside_continuous (h : Lifted K R f z) :
    Continuous (fun p : X × ℝ => outside K R (z p.1) p.2) := by
  have cu : Continuous (fun p : X × ℝ => (p.1,min p.2 (lastStation K))) :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  exact h.cS.add ((h.cR.comp cu).sub (h.cS.comp cu))

open scoped OnePoint

/-- Compactify the ruling parameter. The terminal point is the common
point at infinity in the one-point compactification of three-space. -/
def escape (R : Base τ → ℝ → Space) (f : Base τ → ℝ)
    (z : Base τ) (s : Time) : OnePoint Space :=
  if s.val = 1 then ∞ else ↑(outside K R z (f z + s.val / (1-s.val)))

theorem escape_zero (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (z : Base τ) : escape K R f z 0 = ↑(R z (f z)) := by
  simpa [escape] using congrArg OnePoint.some (outside_eq K (R := R) z (hf.bounds z).2.le)

theorem escape_one (z : Base τ) : escape K R f z 1 = ∞ := by simp [escape]

theorem escape_avoids (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (marks : MarkData K ρ σ f R) {z : Base τ}
    (hu : z ∉ marked K (red τ) R f ∪ marked K (blue τ) R f)
    (s : Time) : escape K R f z s ∉ OnePoint.some '' range K.curve := by
  unfold escape
  split
  · exact OnePoint.infty_notMem_image_coe
  · have hr : f z ≤ f z + s.val / (1 - s.val) :=
      le_add_of_nonneg_right (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))
    rintro ⟨x,hx,he⟩
    exact outside_avoids K m hs hf hclose marks hu hr (OnePoint.coe_injective he ▸ hx)

theorem Lifted.escape_continuous (h : Lifted K R f z) (m : Margins K ρ τ σ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ) :
    Continuous (fun p : X × Time => escape K R f (z p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ct : Continuous (fun q : X × Time => q.2.val) := continuous_snd.subtype_val
  by_cases top : p.2.val = 1
  · rw [ContinuousAt]
    rw [show escape K R f (z p.1) p.2 = ∞ from if_pos top,
        OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨_,hC⟩
    obtain ⟨B,hB⟩ := (isBounded_iff_subset_closedBall (K.curve 0)).mp hC.isBounded
    let A := σ + B + diam (range K.curve)
    have near : ∀ᶠ q : X × Time in 𝓝 p, A * (1-q.2.val) < q.2.val := by
      have hA : Continuous (fun q : X × Time => A * (1-q.2.val)) :=
        continuous_const.mul (continuous_const.sub ct)
      exact hA.continuousAt.eventually_lt ct.continuousAt (by simp [top])
    filter_upwards [near] with q hq
    by_cases atEnd : q.2.val = 1
    · exact Or.inr (show escape K R f (z q.1) q.2 = ∞ from if_pos atEnd)
    · left
      let r := f (z q.1) + q.2.val / (1-q.2.val)
      refine ⟨outside K R (z q.1) r,?_,(if_neg atEnd).symm⟩
      intro hmem
      have hb : dist (outside K R (z q.1) r) (K.curve 0) ≤ B := hB hmem
      have hp := (hf.bounds (z q.1)).1
      have hpos : 0 < 1-q.2.val := sub_pos.mpr (q.2.property.2.lt_of_ne atEnd)
      have hr : 0 ≤ r := add_nonneg hp.le (div_nonneg q.2.property.1 hpos.le)
      have hbot := outside_bound K m hclose (z q.1) hr (mem_range_self (f := K.curve) 0)
      have hup : A < q.2.val / (1-q.2.val) := (lt_div_iff₀ hpos).mpr hq
      unfold A at hup
      unfold r at hbot hb
      linarith
  · have hdiv : ContinuousAt (fun q : X × Time => q.2.val / (1-q.2.val)) p :=
      ct.continuousAt.div (continuous_const.sub ct).continuousAt (sub_ne_zero.mpr (Ne.symm top))
    have cf : ContinuousAt (fun q : X × Time => f (z q.1) + q.2.val / (1-q.2.val)) p :=
      (h.cf.comp continuous_fst).continuousAt.add hdiv
    have cout := (OnePoint.continuous_coe.comp (Lifted.outside_continuous K h)).continuousAt.comp
      (continuous_fst.continuousAt.prodMk_nhds cf)
    apply cout.congr
    filter_upwards [ct.continuousAt.eventually_ne top] with q hq
    exact (if_neg hq).symm

def wrap (a : ℝ) : Time := ⟨Int.fract a,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem wrap_add (a : ℝ) (n : ℤ) : wrap (a + n) = wrap a :=
  Subtype.ext (Int.fract_add_intCast a n)

theorem continuous_wrap {Y : Type*} [TopologicalSpace Y] {a : X → ℝ}
    {g : X × Time → Y} (ha : Continuous a) (hg : Continuous g)
    (he : ∀ x, g (x,0) = g (x,1)) :
    Continuous fun x => g (x,wrap (a x)) := by
  let P := projIcc (0 : ℝ) 1 zero_le_one
  have hp (u : Time) : P u.val = u := projIcc_of_mem _ u.property
  have h : Continuous (fun q : X × ℝ => g (q.1,P q.2)) :=
    hg.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have H : Continuous (fun x => g (x,P (Int.fract (a x)))) := by
    apply ContinuousOn.comp_fract (f := fun x r => g (x,P r)) h.continuousOn ha
    intro x
    rw [show P 0 = 0 from hp 0,show P 1 = 1 from hp 1,he]
  exact H.congr (fun x => congrArg (fun y => g (x,y)) (hp (wrap (a x))))

def loopBase (a : X → ℝ) (d : X → Icc τ (1-τ)) (x : X) : Base τ :=
  (wrap (a x),d x)

theorem loop_lifted (ht : 0 < τ) (cR : Continuous R.uncurry)
    (eR : ∀ d, R (topEdge d) = R (bottom d))
    (cf : Continuous f) (ef : ∀ d, f (topEdge d) = f (bottom d))
    {a : X → ℝ} {d : X → Icc τ (1-τ)} (ha : Continuous a) (hd : Continuous d) :
    Lifted K R f (loopBase a d) := by
  have aux (S : Base τ → ℝ → Space) (c : Continuous S.uncurry)
      (e : ∀ d, S (topEdge d) = S (bottom d)) :
      Continuous fun p : X × ℝ => S (loopBase a d p.1) p.2 := by
    apply continuous_wrap (g := fun q : (X × ℝ) × Time => S (q.2,d q.1.1) q.1.2)
      (ha.comp continuous_fst)
    · exact c.comp ((continuous_snd.prodMk (hd.comp continuous_fst.fst)).prodMk continuous_fst.snd)
    · exact fun p => congrFun (e (d p.1)).symm p.2
  refine ⟨aux _ (secant_continuous K ht) (secant_periodic K),aux _ cR eR,?_⟩
  apply continuous_wrap (g := fun q : X × Time => f (q.2,d q.1)) ha
  · exact cf.comp (continuous_snd.prodMk (hd.comp continuous_fst))
  · exact fun x => (ef (d x)).symm

/-- Topological input needed from the knot exterior. A loop homotopic in the
tube to an n-turn traversal of the knot and contractible in the complement
of the knot in the three-sphere must have n = 0. -/
def TubularEssential (ρ : ℝ) : Prop :=
  ∀ (a : Time → ℝ) (n : ℤ) (A : Time × Time → Space) (B : Time × Time → OnePoint Space),
    Continuous a → a 1 = a 0 + n → Continuous A → Continuous B →
    (∀ t, A (0,t) = A (1,t)) → (∀ t, B (0,t) = B (1,t)) →
    (∀ p, A p ∈ Tube K ρ) → (∀ p, B p ∉ OnePoint.some '' range K.curve) →
    (∀ x, A (x,0) = K.curve (a x)) → (∀ x, B (x,0) = ↑(A (x,1))) →
    (∀ x, B (x,1) = ∞) → n = 0

theorem no_winding (m : Margins K ρ τ σ) (hs : ρ < 1/10) (he : TubularEssential K ρ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d, R (topEdge d) = R (bottom d))
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (marks : MarkData K ρ σ f R) {a : Time → ℝ} {d : Time → Icc τ (1-τ)}
    {n : ℤ} (ha : Continuous a) (hd : Continuous d) (ea : a 1 = a 0 + n) (ed : d 1 = d 0)
    (hu : ∀ x, loopBase a d x ∉ marked K (red τ) R f ∪ marked K (blue τ) R f) :
    n = 0 := by
  have H := loop_lifted K m.tau_pos cR eR hf.continuous ef ha hd
  have ends : loopBase a d 0 = loopBase a d 1 := by simp only [loopBase, ea, ed, wrap_add]
  refine he (fun x => a x + (d x).val) n _ _ (ha.add hd.subtype_val) ?_
    (Lifted.inside_continuous K H) (Lifted.escape_continuous K H m hf hclose) ?_ ?_
    (fun p => inside_mem K m hf hclose _ _) (fun p => escape_avoids K m hs hf hclose marks (hu p.1) p.2)
    ?_ ?_ (fun _ => escape_one K _)
  · simp only [ea, ed]
    ring
  · exact fun t => congrArg (fun z => inside K R f z t) ends
  · exact fun t => congrArg (fun z => escape K R f z t) ends
  · intro x
    rw [inside_zero]
    change K.curve (Int.fract (a x) + (d x).val) = _
    rw [Int.fract,sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := a x + (d x).val) ⌊a x⌋
  · intro x
    rw [inside_one,escape_zero K hf]

end
end Tame.Ray

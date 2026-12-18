module

public import Tame.BoxGaps
public import SignedRayGrid

@[expose] public section

/-! Realize the whole signed list by actual ray escapes.
The radius and paths refer to K itself. No exterior theorem is used.
The continuous escape estimates are adapted from BoxRay. -/
namespace Tame.Ray.Box
open Set Metric Filter Topology
open scoped OnePoint
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {P : Type*} [TopologicalSpace P] {R : Base τ × P → ℝ → Space}

/-- A loop traced in the metric tube, with an actual null homotopy
in the compactified complement. The two squares share their trace. -/
def RayEscape (ρ : ℝ) (n : ℤ) : Prop :=
  ∃ (a : Time → ℝ) (A : Time × Time → Space) (B : Time × Time → OnePoint Space),
    Continuous a ∧ a 1 = a 0 + n ∧ Continuous A ∧ Continuous B ∧
    (∀ t, A (0,t) = A (1,t)) ∧ (∀ t, B (0,t) = B (1,t)) ∧
    (∀ p, A p ∈ Tube K ρ) ∧ (∀ p, B p ∉ OnePoint.some '' range K.curve) ∧
    (∀ x, A (x,0) = K.curve (a x)) ∧ (∀ x, B (x,0) = ↑(A (x,1))) ∧
    (∀ x, B (x,1) = ∞)

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ} {u : X → P}

omit [TopologicalSpace P] in
/-- Continuity up to infinity with varying auxiliary parameters. -/
private theorem signed_escape_continuous (h : Lifted K (secant K) f z)
    (cR : Continuous (fun p : X × ℝ => R (z p.1,u p.1) p.2))
    (m : Margins K ρ τ σ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) :
    Continuous (fun p : X × Time => escape K (slice R (u p.1)) f (z p.1) p.2) := by
  have cu : Continuous (fun p : X × ℝ => (p.1,min p.2 (lastStation K))) :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  have co : Continuous (fun p : X × ℝ => outside K (slice R (u p.1)) (z p.1) p.2) :=
    h.cS.add ((cR.comp cu).sub (h.cS.comp cu))
  rw [continuous_iff_continuousAt]
  intro p
  have ct : Continuous (fun q : X × Time => q.2.val) := continuous_snd.subtype_val
  by_cases top : p.2.val = 1
  · rw [ContinuousAt]
    rw [show escape K (slice R (u p.1)) f (z p.1) p.2 = ∞ from if_pos top,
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
    · exact Or.inr (show escape K (slice R (u q.1)) f (z q.1) q.2 = ∞ from if_pos atEnd)
    · left
      let r := f (z q.1) + q.2.val / (1-q.2.val)
      refine ⟨outside K (slice R (u q.1)) (z q.1) r,?_,(if_neg atEnd).symm⟩
      intro hmem
      have hb : dist (outside K (slice R (u q.1)) (z q.1) r) (K.curve 0) ≤ B := hB hmem
      have hp := (hf.bounds (z q.1)).1
      have hpos : 0 < 1-q.2.val := sub_pos.mpr (q.2.property.2.lt_of_ne atEnd)
      have hr : 0 ≤ r := add_nonneg hp.le (div_nonneg q.2.property.1 hpos.le)
      have hbot := outside_bound K (R := slice R (u q.1)) m (fun y => hclose (y,u q.1)) (z q.1) hr (mem_range_self (f := K.curve) 0)
      have hup : A < q.2.val / (1-q.2.val) := (lt_div_iff₀ hpos).mpr hq
      unfold A at hup
      unfold r at hbot hb
      linarith
  · have hdiv : ContinuousAt (fun q : X × Time => q.2.val / (1-q.2.val)) p :=
      ct.continuousAt.div (continuous_const.sub ct).continuousAt (sub_ne_zero.mpr (Ne.symm top))
    have cf : ContinuousAt (fun q : X × Time => f (z q.1) + q.2.val / (1-q.2.val)) p :=
      (h.cf.comp continuous_fst).continuousAt.add hdiv
    have cout := (OnePoint.continuous_coe.comp co).continuousAt.comp
      (continuous_fst.continuousAt.prodMk_nhds cf)
    apply cout.congr
    filter_upwards [ct.continuousAt.eventually_ne top] with q hq
    exact (if_neg hq).symm

/-- Preserve the integer, including its sign, along the perturbed family. -/
theorem rayEscape_of_path (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    {a : Time → ℝ} {d : Time → Icc τ (1-τ)} {v : Time → P} {n : ℤ}
    (ha : Continuous a) (hd : Continuous d) (hv : Continuous v)
    (ea : a 1 = a 0 + n) (ed : d 1 = d 0) (ev : v 1 = v 0)
    (hu : ∀ x, (loopBase a d x,v x) ∉ marks K (red τ) R f ∪ marks K (blue τ) R f) :
    RayEscape K ρ n := by
  let z := loopBase a d
  have H := loop_lifted K m.tau_pos (secant_continuous K m.tau_pos) (secant_periodic K)
    hf.continuous ef ha hd
  have ends : z 0 = z 1 := by simp only [z,loopBase,ea,ed,wrap_add]
  have cr : Continuous (fun p : Time × ℝ => R (z p.1,v p.1) p.2) := by
    apply continuous_wrap
      (g := fun q : (Time × ℝ) × Time => R ((q.2,d q.1.1),v q.1.1) q.1.2)
      (ha.comp continuous_fst)
    · exact cR.comp (((continuous_snd.prodMk (hd.comp continuous_fst.fst)).prodMk
        (hv.comp continuous_fst.fst)).prodMk continuous_fst.snd)
    · exact fun p => congrFun (eR (d p.1) (v p.1)).symm p.2
  have ci : Continuous (fun p : Time × Time => inside K (slice R (v p.1)) f (z p.1) p.2) := by
    have ct : Continuous (fun p : Time × Time => (p.1,p.2.val * f (z p.1))) :=
      continuous_fst.prodMk (continuous_snd.subtype_val.mul (H.cf.comp continuous_fst))
    have hs := H.cS.comp ct
    have hr := cr.comp ct
    have cs : Continuous (fun p : Time × Time => p.2.val) := continuous_snd.subtype_val
    have hh := hs.add (cs.smul (hr.sub hs))
    convert hh using 1
    funext p
    rfl
  have close (x : Time) : ∀ b, ∀ t ∈ Icc 0 (lastStation K),
      dist (slice R (v x) b t) (secant K b t) ≤ σ := fun b => hclose (b,v x)
  refine ⟨(fun x => a x + (d x).val), _, _, (ha.add hd.subtype_val), ?_,
    ci, (signed_escape_continuous K H cr m hf hclose), ?_, ?_,
    (fun p => inside_mem K m hf (close p.1) _ _),
    (fun p => escape_avoids K m hs hf (close p.1) (slice_marks K m hf cR hclose _)
        (z := z p.1) (hu p.1) p.2),
    ?_, ?_, (fun _ => escape_one K _)⟩
  · simp only [ea,ed]
    ring
  · intro s
    simp only [ev,ends]
  · intro s
    simp only [ev]
    exact congrArg (fun w => escape K (slice R (v 0)) f w s) ends
  · intro x
    rw [inside_zero]
    change K.curve (Int.fract (a x) + (d x).val) = _
    rw [Int.fract,sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := a x + (d x).val) ⌊a x⌋
  · intro x
    rw [inside_one,escape_zero K hf]

end
end Tame.Ray.Box

namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {R : Base τ × (Bool → Time) → ℝ → Space}

/-- Failure at the common zero produces a finite signed family. -/
theorem escapes_of_no_overlap (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    (F : Bool → Base τ × (Bool → Time) → ℝ) (cF : ∀ i, Continuous (F i))
    (eF : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (neg : ∀ i p, p.2 i = 0 → F i p < 0) (pos : ∀ i p, p.2 i = 1 → 0 < F i p)
    (dis : ¬ ∃ p, p ∈ marks K (red τ) R f ∩ marks K (blue τ) R f ∧ ∀ i, F i p = 0) :
    Winding.Total (RayEscape K ρ) 1 := by
  have width : 0 ≤ 1-2*τ := by linarith [m.tau_small]
  let height (y : Time) : Icc τ (1-τ) := ⟨τ+(1-2*τ)*y.val,
    le_add_of_nonneg_right (mul_nonneg width y.property.1),
    by linarith [mul_le_of_le_one_right width y.property.2]⟩
  have ch : Continuous height :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let base (p : Sq Bool) : Base τ × (Bool → Time) := ((p.1,height p.2.1),p.2.2)
  have cb : Continuous base :=
    (continuous_fst.prodMk (ch.comp continuous_snd.fst)).prodMk continuous_snd.snd
  let A := base ⁻¹' marks K (blue τ) R f ∪ {p : Sq Bool | p.2.1 = 0}
  let B := base ⁻¹' marks K (red τ) R f ∪ {p : Sq Bool | p.2.1 = 1}
  have ha : IsClosed A := ((marks_closed K blue_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have hb : IsClosed B := ((marks_closed K red_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have per (u : Bool → Time) (d) : slice R u (topEdge d) = slice R u (bottom d) := eR d u
  have sa : Seam A := fun y => or_congr
    (marked_periodic K ef (per y.2) (C := blue τ) (height y.1) (fun _ => Iff.rfl)) Iff.rfl
  have sb : Seam B := fun y => or_congr
    (marked_periodic K ef (per y.2) (C := red τ) (height y.1) (fun _ => Iff.rfl)) Iff.rfl
  have hd : ∀ p ∈ A ∩ B, ¬ ∀ i, F i (base p) = 0 := by
    rintro p ⟨blueHit|lo,redHit|hi⟩ zeros
    · exact dis ⟨base p,⟨redHit,blueHit⟩,zeros⟩
    · change p.2.1 = 1 at hi
      exact (slice_marks K m hf cR hclose p.2.2).blueRim (base p).1
        (by simp [base,height,hi]; ring) blueHit
    · change p.2.1 = 0 at lo
      exact (slice_marks K m hf cR hclose p.2.2).redRim (base p).1
        (by simp [base,height,lo]) redHit
    · exact zero_ne_one ((show p.2.1 = 0 from lo).symm.trans hi)
  obtain ⟨ns,paths,one⟩ := IntegralGrid.signed_separator ha hb sa sb (fun _ _ => Or.inr rfl)
    (fun _ _ => Or.inr rfl) (fun i p => F i (base p)) (fun i => (cF i).comp cb)
    (fun i y => (eF i (height y.1) y.2).symm) (fun i p => neg i (base p))
    (fun i p => pos i (base p)) hd
  refine ⟨ns,?_,one⟩
  intro n hn
  obtain ⟨p,γ,hγ⟩ := paths n hn
  let a (t : Time) := (γ t).1
  let d (t : Time) := height (γ t).2.1
  let v (t : Time) := (γ t).2.2
  have ea : a 1 = a 0 + n := by simp [a,shift]
  have ed : d 1 = d 0 := by simp [d,shift]
  have ev : v 1 = v 0 := by simp [v,shift]
  apply rayEscape_of_path K m hs hf ef cR eR hclose γ.continuous.fst
    (ch.comp γ.continuous.snd.fst) γ.continuous.snd.snd ea ed ev
  intro x hit
  exact hγ x (hit.elim (fun r => Or.inr (Or.inl r)) (fun b => Or.inl (Or.inl b)))

/-- A record with a common zero of all scalar equations. The perturbation
tolerance and gap bound are fixed before choosing the rays and scalars. -/
theorem opposite_hits_or_escapes (hp : 0 < ρ) (hs : ρ < 1/10) :
    Winding.Total (RayEscape K ρ) 1 ∨
    ∃ τ σ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : Base τ × (Bool → Time) → ℝ → Space, Continuous R.uncurry →
      (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
      ∀ F : Bool → Base τ × (Bool → Time) → ℝ, (∀ i, Continuous (F i)) →
      (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) →
      (∀ i p, p.2 i = 0 → F i p < 0) → (∀ i p, p.2 i = 1 → 0 < F i p) →
      ∃ (p : Base τ × (Bool → Time)) (a b : Time) (r s : ℝ),
        (∀ i, F i p = 0) ∧ Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  by_cases total : Winding.Total (RayEscape K ρ) 1
  · exact Or.inl total
  right
  obtain ⟨τ,σ,f,m,hf,ef,all⟩ := annulus_data K hp hs
  refine ⟨τ,σ,m.tau_pos,m.tau_small,m.sigma_pos,?_⟩
  intro R cR eR hclose F cF eF neg pos
  have hit : ∃ p, p ∈ marks K (red τ) R f ∩ marks K (blue τ) R f ∧ ∀ i, F i p = 0 := by
    by_contra dis
    exact total (escapes_of_no_overlap K m hs hf ef cR eR hclose F cF eF neg pos dis)
  obtain ⟨p,hp,hzero⟩ := hit
  have data := all (slice R p.2) (slice_continuous cR p.2) (fun z => hclose (z,p.2))
  obtain ⟨a,b,r,s,g,h,hr,hs',rest⟩ := data.record p.1 hp
  have zpos := (hf.bounds p.1).1.le
  exact ⟨p,a,b,r,s,hzero,g,h,⟨zpos.trans hr.1,hr.2⟩,⟨zpos.trans hs'.1,hs'.2⟩,rest⟩

end
end Tame.Ray.Box

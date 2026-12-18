module

public import RayExterior

@[expose] public section

/-! Endpoint statements for the two auxiliary equations. A chart on any
ambient copy of the knot can be used. Only the contractions are transported.
In particular all growth equations and all contacts refer to the original K. -/
namespace Tame.Ray.Box
open Set Topology WeakSakuma WeakSakuma.Radial
noncomputable section

/-- Uniform counted contacts for arbitrary continuous joint perturbations
and two face-signed scalar equations. -/
def TwoHits (K : Knot) : Prop :=
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧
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
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s

/-- The specialization to the actual two gaps, measured against the
line WZ. Each multiplier may depend on both gaps and both anchors. -/
def GapHits (K : Knot) (lo hi : ℝ) : Prop :=
    ∃ (ρ τ σ δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2),
      0 < ρ ∧ ρ < 1/10 ∧ 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : FrameBase τ → ℝ → Space, Continuous R.uncurry →
      (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
      (∀ i p, C i p ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo hi) →
      ∃ (p : FrameBase τ) (a b : Time) (r s : ℝ),
        (∀ i, growth K hd hs p i * C i p = level i) ∧
        (∀ i, gap δ p i ∈ Ioo δ (1-δ)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s

theorem TwoHits.paired {K : Knot} (h : TwoHits K)
    {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) : GapHits K lo hi := by
  obtain ⟨ρ,hp,hρ,τ,σ,ht,hτ,hσ,all⟩ := h
  obtain ⟨δ,hd,hs,signs⟩ := growth_faces K pos small
  refine ⟨ρ,τ,σ,δ,hd,hs,hp,hρ,ht,hτ,hσ,?_⟩
  intro R cR eR near C cC eC bounds level hl
  let F (i : Bool) (p : FrameBase τ) := growth K hd hs p i * C i p - level i
  have cf (i) : Continuous (F i) :=
    ((growth_continuous K hd hs i).mul (cC i)).sub continuous_const
  have ef (i d u) : F i (topEdge d,u) = F i (bottom d,u) := by
    unfold F
    rw [growth_seam,eC]
  have neg (i : Bool) (p : FrameBase τ) (e : p.2 i = 0) : F i p < 0 :=
    sub_neg.mpr (((signs ht p i _ (bounds i p)).1 e).trans_le (hl i).1)
  have upper (i : Bool) (p : FrameBase τ) (e : p.2 i = 1) : 0 < F i p :=
    sub_pos.mpr ((hl i).2.trans_lt ((signs ht p i _ (bounds i p)).2 e))
  obtain ⟨p,a,b,r,s,zeros,rest⟩ := all R cR eR near F cf ef neg upper
  refine ⟨p,a,b,r,s,fun i => sub_eq_zero.mp (zeros i),?_,rest⟩
  intro i
  have a0 : 0 < (p.2 i).val := (p.2 i).property.1.lt_of_ne (fun e =>
    (neg i p (Subtype.ext e.symm)).ne (zeros i))
  have a1 : (p.2 i).val < 1 := (p.2 i).property.2.lt_of_ne (fun e =>
    (upper i p (Subtype.ext e)).ne (zeros i).symm)
  have w : 0 < 1-2*δ := by linarith
  exact ⟨lt_add_of_pos_right _ (mul_pos w a0),
    by unfold gap; linarith [mul_lt_mul_of_pos_left a1 w]⟩


/-- No choice of chart is needed for this formulation. -/
theorem escapes_at_every_scale {K : Knot} (fail : ¬ TwoHits K)
    {ρ : ℝ} (hp : 0 < ρ) (hs : ρ < 1/10) : Winding.Total (RayEscape K ρ) 1 := by
  exact (opposite_hits_or_escapes K hp hs).resolve_right (fun r => fail ⟨ρ,hp,hs,r⟩)

namespace ChartOn

/-- A tube defined only on the closed double square suffices. -/
theorem of_closed_chart {E : Type} [TopologicalSpace E]
    {K : Knot} {e : Space ≃ₜ E} (j : ↥DoubleTube → E)
    (cj : Continuous j) (inj : Function.Injective j)
    (op : IsOpen (j '' (Subtype.val ⁻¹' OpenDouble)))
    (im : e '' range K.curve = j '' {p : ↥DoubleTube | p.val.2 = 0}) :
    ChartOn K e (extendChart j) := by
  refine ⟨extendChart_continuous j cj,extendChart_inj j inj,extendChart_open j op,?_⟩
  unfold core
  rw [extendChart_image j (S := {p : Domain | p.2 = 0})]
  · exact im
  · intro p hp
    change p.2 = 0 at hp
    simp [DoubleTube,hp]

section
variable {E : Type} [TopologicalSpace E] [T2Space E]
variable {K : Knot} {F : Domain → E} {e : Space ≃ₜ E} (C : ChartOn K e F)
include C

/-- The constants are fixed before R and G. A failure for this single
choice of R and G produces the signed family from its own unmarked walks. -/
theorem total_from_one_test :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧
    ∃ τ σ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : Base τ × (Bool → Time) → ℝ → Space, Continuous R.uncurry →
      (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
      ∀ G : Bool → Base τ × (Bool → Time) → ℝ, (∀ i, Continuous (G i)) →
      (∀ i d u, G i (topEdge d,u) = G i (bottom d,u)) →
      (∀ i p, p.2 i = 0 → G i p < 0) → (∀ i p, p.2 i = 1 → 0 < G i p) →
      (¬ ∃ (p : Base τ × (Bool → Time)) (a b : Time) (r s : ℝ),
        (∀ i, G i p = 0) ∧ Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s) →
        TotalOne (OnePoint.some ∘ F) := by
  obtain ⟨ρ,hp,hs,near⟩ := C.radius
  obtain ⟨τ,σ,f,m,hf,ef,all⟩ := annulus_data K hp hs
  refine ⟨ρ,hp,hs,τ,σ,m.tau_pos,m.tau_small,m.sigma_pos,?_⟩
  intro R cR eR hclose G cG eG neg pos fail
  apply C.total_of_escapes hp near
  apply escapes_of_no_overlap K m hs hf ef cR eR hclose G cG eG neg pos
  rintro ⟨p,hit,hzero⟩
  have data := all (slice R p.2) (slice_continuous cR p.2) (fun z => hclose (z,p.2))
  obtain ⟨a,b,r,s,g,h,hr,hs',rest⟩ := data.record p.1 hit
  have zpos := (hf.bounds p.1).1.le
  exact fail ⟨p,a,b,r,s,hzero,g,h,⟨zpos.trans hr.1,hr.2⟩,⟨zpos.trans hs'.1,hs'.2⟩,rest⟩

/-- The exact exterior family from failure of uniform simultaneous hits. -/
theorem total_of_failure (fail : ¬ TwoHits K) : TotalOne (OnePoint.some ∘ F) := by
  obtain ⟨ρ,hp,hs,near⟩ := C.radius
  exact C.total_of_escapes hp near (escapes_at_every_scale fail hp hs)

/-- No signed family of total one suffices. Individual nonzero winding
numbers need not be ruled out. -/
theorem hits_of_no_total (no : ¬ TotalOne (OnePoint.some ∘ F)) : TwoHits K := by
  by_contra fail
  exact no (C.total_of_failure fail)

theorem total_of_gap_failure {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4)
    (fail : ¬ GapHits K lo hi) : TotalOne (OnePoint.some ∘ F) :=
  C.total_of_failure (fun h => fail (h.paired pos small))

theorem paired_gap_hits_of_no_total (no : ¬ TotalOne (OnePoint.some ∘ F))
    {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    GapHits K lo hi :=
  (C.hits_of_no_total no).paired pos small

/-- Expanded statement for use without unfolding GapHits. -/
theorem original_curve_contacts (no : ¬ TotalOne (OnePoint.some ∘ F))
    {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    ∃ (ρ τ σ δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2),
      0 < ρ ∧ ρ < 1/10 ∧ 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : FrameBase τ → ℝ → Space, Continuous R.uncurry →
      (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
      (∀ i p, C i p ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo hi) →
      ∃ (p : FrameBase τ) (a b : Time) (r s : ℝ),
        (∀ i, growth K hd hs p i * C i p = level i) ∧
        (∀ i, gap δ p i ∈ Ioo δ (1-δ)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s :=
  C.paired_gap_hits_of_no_total no pos small

end

section
open WeakSakuma.Tower
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Knot} {F : Domain → E} {e : Space ≃ₜ E} (C : ChartOn K e F)
include C

/-- Applying piece 1. The filling has a simple prescribed boundary
and an isolated collar. It is not claimed to be an embedded disk. -/
theorem contacts_or_tower (dim : 3 ≤ Module.finrank ℝ E)
    {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    GapHits K lo hi ∨
    ∃ (m : ℤ) (f : StandardDisk → E), IsClosedEmbedding (slope F m) ∧
      ProperMap F m f ∧
      ∃ (n : ℕ) (L : Carrier f n) (B : Stage ↥L.block) (j : ℕ),
        L.Last B j (core F)ᶜ ∧
        (∀ z w, 1/2 < ‖z.val‖ → B.f (L.graph z) = B.f (L.graph w) → z = w) ∧
        IsClosedEmbedding (fun s => B.f (L.graph (diskBoundary s))) := by
  by_cases hit : GapHits K lo hi
  · exact Or.inl hit
  exact Or.inr (winding_one_tower dim C.continuous C.injective C.interior
    (C.total_of_gap_failure pos small hit))

/-- Even a single ordinary-space winding-one obstruction suffices.
All compactification and reduction steps are applied here. -/
theorem hits_of_no_single (dim : 3 ≤ Module.finrank ℝ E)
    (no : ¬ ExteriorWinding F 1) : TwoHits K := by
  apply C.hits_of_no_total
  intro total
  exact no ((signed_iff_single C.continuous C.injective C.interior).mp
    ((total_compactification dim C.continuous).mp total))

theorem hits_of_no_proper_map (dim : 3 ≤ Module.finrank ℝ E)
    (no : ∀ (m : ℤ) (f : StandardDisk → E), ¬ ProperMap F m f) : TwoHits K := by
  apply C.hits_of_no_total
  intro total
  obtain ⟨m,_,f,h⟩ := (winding_one_disk dim C.continuous C.injective C.interior).mp total
  exact no m f h

/-- The no-total premise can equally be discharged by the later disk
replacement step together with a topological obstruction to a core disk. -/
theorem hits_of_replacement (dim : 3 ≤ Module.finrank ℝ E)
    (replaceDisk : SlopeReplacement F)
    (noDisk : ¬ ∃ g : StandardDisk → E, IsClosedEmbedding g ∧
      ∀ s, g (diskBoundary s) = F (s,0)) : TwoHits K := by
  exact C.hits_of_no_total fun total => noDisk (compactified_core_disk dim
    C.continuous C.injective C.interior total replaceDisk)

end
end ChartOn
end
end Tame.Ray.Box

namespace Tame.Ray.Box
open Set WeakSakuma WeakSakuma.Radial
noncomputable section

/-- A concrete instance with no perturbation and both multipliers one.
The four successive circle offsets are 0, a, the base gap, and b.
Both hits are strictly beyond the second base point on a single ray. -/
def OnSecant (K : Knot) (level : Bool → ℝ) : Prop :=
  ∃ (τ δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ)
      (a b : Time) (r s : ℝ),
    0 < τ ∧ τ < 1/4 ∧
    (∀ i, growth K hd hs p i = level i) ∧
    (∀ i, gap δ p i ∈ Ioo δ (1-δ)) ∧
    0 < a.val ∧ a.val < p.1.2.val ∧ p.1.2.val < b.val ∧ b.val < 1 ∧
    0 < r ∧ 0 < s ∧ r ≠ s ∧
    secant K p.1 r = K.curve (p.1.1.val + a.val) ∧
    secant K p.1 s = K.curve (p.1.1.val + b.val)

theorem TwoHits.on_secant {K : Knot} (h : TwoHits K)
    (level : Bool → ℝ) (hl : ∀ i, level i ∈ Ioo 0 (3/4 : ℝ)) :
    OnSecant K level := by
  let lo := min (level false) (level true)
  let hi := max (level false) (level true)
  have low : 0 < lo := lt_min (hl _).1 (hl _).1
  have high : hi < 3/4 := max_lt (hl _).2 (hl _).2
  obtain ⟨ρ,τ,σ,δ,hd,hs,hρ,_,ht,ht',hp,all⟩ := h.paired low high
  let R : FrameBase τ → ℝ → Space := fun p => secant K p.1
  have cR : Continuous R.uncurry := by
    have hh := (secant_continuous K ht).comp
      (show Continuous (fun p : FrameBase τ × ℝ => (p.1.1,p.2)) from
        continuous_fst.fst.prodMk continuous_snd)
    exact hh
  have bounds (i : Bool) : level i ∈ Icc lo hi := by
    cases i
    · exact ⟨min_le_left _ _,le_max_left _ _⟩
    · exact ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨p,a,b,r,s,eq,gapIn,⟨ga,gb,gc,gd⟩,apart,hr,hS,hitA,hitB,pr,ps⟩ :=
    all R cR (fun d _ => secant_periodic K d)
      (fun p t _ => by simpa only [R,dist_self] using hp.le)
      (fun _ _ => 1) (fun _ => continuous_const) (fun _ _ _ => rfl)
      (fun _ _ => by constructor <;> norm_num) level bounds
  have positive (x : ℝ) (hx : 0 ≤ x)
      (bound : ρ^2 / 2 ≤ progress (range K.curve) (secant K) p.1 x) : 0 < x := by
    refine hx.lt_of_ne ?_
    intro zero
    rw [← zero,progress_zero] at bound
    exact (not_lt.mpr bound) (by positivity)
  exact ⟨τ,δ,hd,hs,p,a,b,r,s,ht,ht',fun i => by simpa using eq i,gapIn,
    hp.trans_le ga,sub_pos.mp (hp.trans_le gb),sub_pos.mp (hp.trans_le gc),
    sub_pos.mp (hp.trans_le gd),positive r hr.1 pr,positive s hS.1 ps,
    sub_ne_zero.mp (abs_pos.mp (hp.trans_le apart)),hitA,hitB⟩

/-- The single-loop obstruction is in ordinary three-space. The two
contact equations refer literally to the original knot parametrization. -/
theorem ChartOn.secant_or_single {K : Knot} {F : Domain → Space}
    {e : Space ≃ₜ Space} (C : ChartOn K e F)
    (level : Bool → ℝ) (hl : ∀ i, level i ∈ Ioo 0 (3/4 : ℝ)) :
    OnSecant K level ∨ ExteriorWinding F 1 := by
  have dim : 3 ≤ Module.finrank ℝ Space := by simp [Space,finrank_euclideanSpace]
  by_cases one : ExteriorWinding F 1
  · exact Or.inr one
  exact Or.inl ((C.hits_of_no_single dim one).on_secant level hl)

end
end Tame.Ray.Box

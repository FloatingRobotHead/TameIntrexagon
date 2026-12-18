module

public import Tame.Statement
public import Tame.Ray
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
Secant rays of the parametrized knot of the main statement. We use the closed
parameter rectangle [0,1] × [τ,1−τ] and verify that the rays and their
cutoffs agree at the two edges identified in the annulus.
-/
noncomputable section
open Set Metric
namespace Tame.Ray

variable (K : Knot)

theorem knot_fract (x : ℝ) : K.curve (Int.fract x) = K.curve x := by
  simpa only [Int.fract, mul_one] using K.periodic.sub_int_mul_eq (x := x) ⌊x⌋

theorem knot_distinct {a b : ℝ} (h : a < b) (h' : b < a + 1) : K.curve a ≠ K.curve b := by
  intro eq
  have hf : Int.fract a = Int.fract b :=
    K.embedded ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩
      ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩
      ((knot_fract K a).trans (eq.trans (knot_fract K b).symm))
  have hgap : (⌊a⌋ : ℝ) + 1 ≤ (⌊b⌋ : ℝ) := by
    have hh : ⌊a⌋ < ⌊b⌋ := by
      exact_mod_cast (show (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) by
        linarith [Int.fract_add_floor a, Int.fract_add_floor b])
    exact_mod_cast Int.add_one_le_of_lt hh
  linarith [Int.fract_add_floor a, Int.fract_add_floor b]

theorem knot_compact : IsCompact (range K.curve) := by
  have he : range K.curve = K.curve '' Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s,rfl⟩
    exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, knot_fract K s⟩
  rw [he]
  exact isCompact_Icc.image K.continuous

/-- First coordinate is the initial parameter; the second is the forward gap. -/
abbrev Base (τ : ℝ) := Time × Icc τ (1-τ)

variable {τ : ℝ}

def first (z : Base τ) : Space := K.curve z.1
def second (z : Base τ) : Space := K.curve (z.1.val + z.2.val)
def direction (z : Base τ) : Space :=
  ‖second K z - first K z‖⁻¹ • (second K z - first K z)

def secant (z : Base τ) (r : ℝ) : Space := second K z + r • direction K z

theorem secant_nonzero (hτ : 0 < τ) (z : Base τ) : second K z - first K z ≠ 0 :=
  sub_ne_zero.mpr (knot_distinct K
    (show z.1.val < z.1.val + z.2.val by linarith [z.2.property.1])
    (by linarith [z.2.property.2])).symm

theorem secant_continuous (hτ : 0 < τ) : Continuous (secant K (τ := τ)).uncurry := by
  have hP : Continuous (first K (τ := τ)) := K.continuous.comp continuous_fst.subtype_val
  have hQ : Continuous (second K (τ := τ)) :=
    K.continuous.comp (continuous_fst.subtype_val.add continuous_snd.subtype_val)
  have hD : Continuous (direction K (τ := τ)) :=
    ((hQ.sub hP).norm.inv₀ fun z => norm_ne_zero_iff.mpr (secant_nonzero K hτ z)).smul
      (hQ.sub hP)
  exact (hQ.comp continuous_fst).add (continuous_snd.smul (hD.comp continuous_fst))

theorem secant_isometry (hτ : 0 < τ) (z : Base τ) : Isometry (secant K z) := by
  have hd : ‖direction K z‖ = 1 := by
    rw [direction, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (secant_nonzero K hτ z))]
  apply isometry_iff_dist_eq.mpr
  intro a b
  rw [dist_eq_norm, secant, secant, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, hd, mul_one, Real.norm_eq_abs, Real.dist_eq]

@[simp] theorem secant_zero (z : Base τ) : secant K z 0 = second K z := by
  simp [secant]

theorem secant_first (hτ : 0 < τ) (z : Base τ) :
    secant K z (-‖second K z - first K z‖) = first K z := by
  rw [secant, direction, smul_smul, neg_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (secant_nonzero K hτ z)), neg_smul, one_smul]
  abel

theorem secant_mem (z : Base τ) : secant K z 0 ∈ range K.curve := by
  rw [secant_zero]
  exact ⟨_, rfl⟩

def bottom (t : Icc τ (1 - τ)) : Base τ := (⟨0, ⟨le_rfl,zero_le_one⟩⟩,t)
def topEdge (t : Icc τ (1 - τ)) : Base τ := (⟨1, ⟨zero_le_one,le_rfl⟩⟩,t)

theorem secant_periodic (t : Icc τ (1 - τ)) :
    secant K (topEdge t) = secant K (bottom t) := by
  have hP : first K (topEdge t) = first K (bottom t) := by
    simpa [first, topEdge, bottom] using K.periodic 0
  have hQ : second K (topEdge t) = second K (bottom t) := by
    simpa [second, topEdge, bottom, add_comm] using K.periodic (t : ℝ)
  funext r
  rw [secant, secant, direction, direction, hP, hQ]

/-- The continuous cutoff exists for the genuine secants of every continuous knot.
The equality of the identified edge values is part of the conclusion. -/
theorem knot_cutoff (hτ : 0 < τ) {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1/10) :
    ∃ f : Base τ → ℝ,
      IsCutoff (range K.curve) (secant K) ρ f ∧
      (∀ t, f (topEdge t) = f (bottom t)) := by
  obtain ⟨f,hf,_⟩ := existsUnique_cutoff (knot_compact K) (secant_continuous K hτ)
    (secant_isometry K hτ) (secant_mem K) hp hsmall
  refine ⟨f,hf,fun t => (hf.equation (bottom t) _).mp ?_⟩
  have h := (hf.equation (topEdge t) _).mpr rfl
  unfold tilted progress at h ⊢
  rw [secant_periodic K t] at h
  exact h


/-- The offset from the initial parameter is represented on [0,1]. -/
def travel (p : Base τ × Time) : Space := K.curve (p.1.1.val + p.2.val)

theorem travel_continuous : Continuous (travel K (τ := τ)) :=
  K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_snd.subtype_val)

/-- Closed subarcs for the two colors. The trimming is uniform in the base. -/
def red (τ : ℝ) : Set (Base τ × Time) :=
  {p | 2*τ ≤ p.2.val ∧ p.2.val + 2*τ ≤ p.1.2.val}

def blue (τ : ℝ) : Set (Base τ × Time) :=
  {p | p.1.2.val + 2*τ ≤ p.2.val ∧ p.2.val + 2*τ ≤ 1}

theorem red_closed : IsClosed (red τ) :=
  (isClosed_le continuous_const continuous_snd.subtype_val).inter
    (isClosed_le (continuous_snd.subtype_val.add continuous_const) continuous_fst.snd.subtype_val)

theorem blue_closed : IsClosed (blue τ) :=
  (isClosed_le (continuous_fst.snd.subtype_val.add continuous_const)
    continuous_snd.subtype_val).inter
      (isClosed_le (continuous_snd.subtype_val.add continuous_const) continuous_const)

theorem colors_distinct (hτ : 0 < τ) (z : Base τ) (a b : Time)
    (ha : (z,a) ∈ red τ) (hb : (z,b) ∈ blue τ) :
    travel K (z,a) ≠ travel K (z,b) := by
  change 2*τ ≤ a.val ∧ a.val + 2*τ ≤ z.2.val at ha
  change z.2.val + 2*τ ≤ b.val ∧ b.val + 2*τ ≤ 1 at hb
  exact knot_distinct K (show z.1.val + a.val < z.1.val + b.val by linarith) (by linarith)

/-- The four cyclic gaps are the distances from the initial point to the
red hit, from that hit to the second point, from there to the blue hit and
from that hit back to the initial point. -/
def Gaps (z : Base τ) (a b : Time) (σ : ℝ) : Prop :=
  σ ≤ a.val ∧ σ ≤ z.2.val - a.val ∧ σ ≤ b.val - z.2.val ∧ σ ≤ 1 - b.val

/-- Uniform clearance for a counted hit, regardless of the perturbation.
All three distances are measured in the lifted parameter interval. -/
structure Margins (ρ τ σ : ℝ) : Prop where
  tau_pos : 0 < τ
  tau_small : τ < 1/4
  sigma_pos : 0 < σ
  sigma_small : σ ≤ ρ/2
  trim : ∀ (z : Base τ) (a : Time) (r : ℝ),
    0 ≤ r → ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r →
    dist (travel K (z,a)) (secant K z r) ≤ σ →
    (a.val ≤ z.2.val → (z,a) ∈ red τ) ∧
    (z.2.val ≤ a.val → (z,a) ∈ blue τ)
  separate : ∀ (z : Base τ) (a b : Time) (r s : ℝ),
    (z,a) ∈ red τ → (z,b) ∈ blue τ →
    dist (travel K (z,a)) (secant K z r) ≤ σ →
    dist (travel K (z,b)) (secant K z s) ≤ σ →
    Gaps z a b σ ∧ σ ≤ |r-s|

theorem knot_margins {ρ : ℝ} (hp : 0 < ρ) : ∃ τ σ, Margins K ρ τ σ := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.uniformContinuousOn_of_continuous
      K.continuous.continuousOn) (ρ/2) (by linarith)
  let τ := min (δ/3) (1/8)
  have hτ : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ' : τ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨η, hη, hsep⟩ := uniform_station_separation (travel_continuous K)
    red_closed blue_closed (colors_distinct K hτ) (secant_isometry K hτ)
  let σ := min τ (min (ρ/2) η)
  have hσ : 0 < σ := lt_min hτ (lt_min (by linarith) hη)
  have hστ : σ ≤ τ := min_le_left _ _
  have hσρ : σ ≤ ρ/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hση : σ ≤ η := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨τ,σ,hτ,hτ',hσ,hσρ,?_,?_⟩
  · intro z a r hr hc hd
    have hiso := secant_isometry K hτ z
    have hg := counted_ge hiso (secant_mem K z) hr hc
    have away (u s : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ≤ 0)
        (he : secant K z s = K.curve (z.1.val + u)) : 2*τ < |a.val - u| := by
      by_contra! h
      have hnear := hcont (z.1.val + a.val)
        ⟨add_nonneg z.1.property.1 a.property.1, by linarith [z.1.property.2, a.property.2]⟩
        (z.1.val + u)
        ⟨add_nonneg z.1.property.1 hu.1, by linarith [z.1.property.2, hu.2]⟩
        (by rw [Real.dist_eq, add_sub_add_left_eq_sub]
            linarith [show τ ≤ δ/3 from min_le_left _ _])
      change dist (travel K (z,a)) (K.curve (z.1.val + u)) < ρ/2 at hnear
      rw [← he] at hnear
      have htri := dist_triangle (secant K z r) (travel K (z,a)) (secant K z s)
      rw [hiso.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ r-s),
        dist_comm (secant K z r) (travel K (z,a))] at htri
      linarith
    have hfirst := secant_first K hτ z
    have hp0 := away 0 _ ⟨le_rfl,zero_le_one⟩ (neg_nonpos.mpr (norm_nonneg _))
      (by rw [add_zero]; exact hfirst)
    have hp1 := away 1 _ ⟨zero_le_one,le_rfl⟩ (neg_nonpos.mpr (norm_nonneg _))
      (by rw [K.periodic]; exact hfirst)
    have hp2 := away z.2.val 0
      ⟨hτ.le.trans z.2.property.1, z.2.property.2.trans (by linarith)⟩
      le_rfl (secant_zero K z)
    rw [sub_zero, abs_of_nonneg a.property.1] at hp0
    rw [abs_of_nonpos (sub_nonpos.mpr a.property.2)] at hp1
    constructor
    · intro ha
      rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hp2
      exact ⟨hp0.le, show a.val + 2*τ ≤ z.2.val by linarith⟩
    · intro ha
      rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hp2
      exact ⟨show z.2.val + 2*τ ≤ a.val by linarith,
        show a.val + 2*τ ≤ 1 by linarith⟩
  · intro z a b r s ha hb hra hsb
    have hm := (hsep z a b r s ha hb (hra.trans hση) (hsb.trans hση)).2
    change 2*τ ≤ a.val ∧ a.val + 2*τ ≤ z.2.val at ha
    change z.2.val + 2*τ ≤ b.val ∧ b.val + 2*τ ≤ 1 at hb
    refine ⟨?_,hση.trans hm⟩
    unfold Gaps
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩


/-- The projected marks are defined with closed *trimmed* arcs.
We show below that the trimming removes no hit after the cutoff. -/
def marked (C : Set (Base τ × Time)) (R : Base τ → ℝ → Space) (f : Base τ → ℝ) :
    Set (Base τ) :=
  Prod.fst '' hitSet C (travel K) R f (diam (range K.curve) + 2)

theorem marked_iff {C : Set (Base τ × Time)} {R : Base τ → ℝ → Space} {f : Base τ → ℝ}
    {z : Base τ} :
    z ∈ marked K C R f ↔
      ∃ t ∈ Icc (f z) (diam (range K.curve) + 2), ∃ a, (z,a) ∈ C ∧ R z t = travel K (z,a) := by
  constructor
  · rintro ⟨⟨z,t⟩,⟨ht,h⟩,rfl⟩
    exact ⟨t,ht,h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨(z,t),⟨ht,h⟩,rfl⟩

/-- The analytical properties of the two colors on the annulus. The sole
existence conclusion for a pair of hits here is conditional on overlap of
the mark sets. Forcing that overlap is a separate topological problem. -/
structure MarkData (ρ σ : ℝ) (f : Base τ → ℝ) (R : Base τ → ℝ → Space) : Prop where
  redClosed : IsClosed (marked K (red τ) R f)
  blueClosed : IsClosed (marked K (blue τ) R f)
  redRim : ∀ z : Base τ, z.2.val = τ → z ∉ marked K (red τ) R f
  blueRim : ∀ z : Base τ, z.2.val = 1-τ → z ∉ marked K (blue τ) R f
  cover : ∀ z : Base τ, ∀ r ∈ Icc (f z) (diam (range K.curve) + 2),
    R z r ∈ range K.curve → z ∈ marked K (red τ) R f ∪ marked K (blue τ) R f
  record : ∀ z : Base τ, z ∈ marked K (red τ) R f ∩ marked K (blue τ) R f →
    ∃ (a b : Time) (r s : ℝ), Gaps z a b σ ∧ σ ≤ |r-s| ∧
      r ∈ Icc (f z) (diam (range K.curve) + 2) ∧ s ∈ Icc (f z) (diam (range K.curve) + 2) ∧
      R z r = travel K (z,a) ∧ R z s = travel K (z,b) ∧
      ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r ∧
      ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z s

theorem travel_surj (z : Base τ) (x : Space) (hx : x ∈ range K.curve) :
    ∃ a, x = travel K (z,a) := by
  obtain ⟨t,rfl⟩ := hx
  let a := t - z.1.val
  refine ⟨⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, ?_⟩
  change K.curve t = K.curve (z.1.val + Int.fract a)
  rw [show z.1.val + Int.fract a = t - (⌊a⌋ : ℝ) by
    linarith [show a = t - z.1.val by rfl,Int.fract_add_floor a]]
  simpa only [mul_one] using (K.periodic.sub_int_mul_eq (x := t) ⌊a⌋).symm

theorem mark_data {ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}
    (m : Margins K ρ τ σ) (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hR : Continuous R.uncurry)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (diam (range K.curve) + 2), dist (R z t) (secant K z t) ≤ σ) :
    MarkData K ρ σ f R := by
  have closedC (C : Set (Base τ × Time)) (hC : IsClosed C) : IsClosed (marked K C R f) :=
    ((compact_hits hC (travel_continuous K) hR hf.continuous
      (fun z => (hf.bounds z).1.le) (diam (range K.curve) + 2)).image continuous_fst).isClosed
  have near (z : Base τ) (a : Time) (r : ℝ) (hr : r ∈ Icc (f z) (diam (range K.curve) + 2))
      (he : R z r = travel K (z,a)) : dist (travel K (z,a)) (secant K z r) ≤ σ := by
    rw [← he]
    exact hclose z r ⟨le_trans (hf.bounds z).1.le hr.1,hr.2⟩
  refine ⟨closedC _ red_closed, closedC _ blue_closed, ?_, ?_, ?_, ?_⟩
  · intro z hz hm
    obtain ⟨r,_,a,ha,_⟩ := (marked_iff K).mp hm
    change 2*τ ≤ a.val ∧ a.val + 2*τ ≤ z.2.val at ha
    linarith [m.tau_pos]
  · intro z hz hm
    obtain ⟨r,_,a,ha,_⟩ := (marked_iff K).mp hm
    change z.2.val + 2*τ ≤ a.val ∧ a.val + 2*τ ≤ 1 at ha
    linarith [m.tau_pos]
  · intro z r hr hh
    obtain ⟨a,ha⟩ := travel_surj K z _ hh
    have htrim := m.trim z a r ((hf.bounds z).1.le.trans hr.1)
      (hf.counted z r hr.1) (near z a r hr ha)
    rcases le_total a.val z.2.val with h | h
    · exact Or.inl ((marked_iff K).mpr ⟨r,hr,a,htrim.1 h,ha⟩)
    · exact Or.inr ((marked_iff K).mpr ⟨r,hr,a,htrim.2 h,ha⟩)
  · rintro z ⟨hr,hb⟩
    obtain ⟨r,hr,a,ha,he⟩ := (marked_iff K).mp hr
    obtain ⟨s,hs,b,hb,he'⟩ := (marked_iff K).mp hb
    have hsep := m.separate z a b r s ha hb (near z a r hr he) (near z b s hs he')
    exact ⟨a,b,r,s,hsep.1,hsep.2,hr,hs,he,he',hf.counted z r hr.1,hf.counted z s hs.1⟩

/-- All constants and the cutoff are selected *before* the changed ray.
Neither a bound on contact multiplicities nor a smoothness assumption occurs. -/
theorem annulus_data {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1/10) :
    ∃ τ σ, ∃ f : Base τ → ℝ, Margins K ρ τ σ ∧ IsCutoff (range K.curve) (secant K) ρ f ∧
      (∀ t, f (topEdge t) = f (bottom t)) ∧
      ∀ R : Base τ → ℝ → Space, Continuous R.uncurry →
      (∀ z, ∀ t ∈ Icc 0 (diam (range K.curve) + 2), dist (R z t) (secant K z t) ≤ σ) →
        MarkData K ρ σ f R := by
  obtain ⟨τ,σ,m⟩ := knot_margins K hp
  obtain ⟨f,hf,hs⟩ := knot_cutoff K m.tau_pos hp hsmall
  exact ⟨τ,σ,f,m,hf,hs,fun _ => mark_data K m hf⟩

end Tame.Ray

module

public import Tame.BoxRay
public import Tame.BoxSeparator

@[expose] public section

/-!
# Simultaneous opposite hits and scalar constraints

The annulus is augmented by one unit interval per scalar constraint.
A record is obtained with all scalar equations satisfied at the same
base and with bounds chosen independently of the equations.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {ι : Type} [Fintype ι] {R : Base τ × (ι → Time) → ℝ → Space}

theorem overlap_of_essential (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (he : TubularEssential K ρ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    (F : ι → Base τ × (ι → Time) → ℝ) (cF : ∀ i, Continuous (F i))
    (eF : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (neg : ∀ i p, p.2 i = 0 → F i p < 0) (pos : ∀ i p, p.2 i = 1 → 0 < F i p) :
    ∃ p, p ∈ marks K (red τ) R f ∩ marks K (blue τ) R f ∧ ∀ i, F i p = 0 := by
  by_contra dis
  have width : 0 ≤ 1-2*τ := by linarith [m.tau_small]
  let height (y : Time) : Icc τ (1-τ) := ⟨τ+(1-2*τ)*y.val,
    le_add_of_nonneg_right (mul_nonneg width y.property.1),
    by linarith [mul_le_of_le_one_right width y.property.2]⟩
  have ch : Continuous height :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let base (p : Sq ι) : Base τ × (ι → Time) := ((p.1,height p.2.1),p.2.2)
  have cb : Continuous base :=
    (continuous_fst.prodMk (ch.comp continuous_snd.fst)).prodMk continuous_snd.snd
  let A := base ⁻¹' marks K (blue τ) R f ∪ {p : Sq ι | p.2.1 = 0}
  let B := base ⁻¹' marks K (red τ) R f ∪ {p : Sq ι | p.2.1 = 1}
  have ha : IsClosed A := ((marks_closed K blue_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have hb : IsClosed B := ((marks_closed K red_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have per (u : ι → Time) (d) : slice R u (topEdge d) = slice R u (bottom d) := eR d u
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
  obtain ⟨p,n,hn,γ,hγ⟩ := separator ha hb sa sb (fun _ _ => Or.inr rfl)
    (fun _ _ => Or.inr rfl) (fun i p => F i (base p)) (fun i => (cF i).comp cb)
    (fun i y => (eF i (height y.1) y.2).symm) (fun i p => neg i (base p))
    (fun i p => pos i (base p)) hd
  let a (t : Time) := (γ t).1
  let d (t : Time) := height (γ t).2.1
  let v (t : Time) := (γ t).2.2
  have ea : a 1 = a 0 + n := by simp [a,shift]
  have ed : d 1 = d 0 := by simp [d,shift]
  have ev : v 1 = v 0 := by simp [v,shift]
  apply hn
  apply no_winding K m hs he hf ef cR eR hclose γ.continuous.fst
    (ch.comp γ.continuous.snd.fst) γ.continuous.snd.snd ea ed ev
  intro x hit
  exact hγ x (hit.elim (fun r => Or.inr (Or.inl r)) (fun b => Or.inl (Or.inl b)))

/-- A record with a common zero of all scalar equations. The perturbation
tolerance and gap bound are fixed before choosing the rays and scalars. -/
theorem opposite_hits (hp : 0 < ρ) (hs : ρ < 1/10) (he : TubularEssential K ρ) :
    ∃ τ σ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : Base τ × (ι → Time) → ℝ → Space, Continuous R.uncurry →
      (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
      ∀ F : ι → Base τ × (ι → Time) → ℝ, (∀ i, Continuous (F i)) →
      (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) →
      (∀ i p, p.2 i = 0 → F i p < 0) → (∀ i p, p.2 i = 1 → 0 < F i p) →
      ∃ (p : Base τ × (ι → Time)) (a b : Time) (r s : ℝ),
        (∀ i, F i p = 0) ∧ Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  obtain ⟨τ,σ,f,m,hf,ef,all⟩ := annulus_data K hp hs
  refine ⟨τ,σ,m.tau_pos,m.tau_small,m.sigma_pos,?_⟩
  intro R cR eR hclose F cF eF neg pos
  obtain ⟨p,hp,hzero⟩ := overlap_of_essential K m hs he hf ef cR eR hclose F cF eF neg pos
  have data := all (slice R p.2) (slice_continuous cR p.2) (fun z => hclose (z,p.2))
  obtain ⟨a,b,r,s,g,h,hr,hs',rest⟩ := data.record p.1 hp
  have zpos := (hf.bounds p.1).1.le
  exact ⟨p,a,b,r,s,hzero,g,h,⟨zpos.trans hr.1,hr.2⟩,⟨zpos.trans hs'.1,hs'.2⟩,rest⟩

/-- The auxiliary-variable lemma with only the local knot-topology input. -/
theorem opposite_hits_of_incompressible (h : LocalIncompressible K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧
    ∃ τ σ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : Base τ × (ι → Time) → ℝ → Space, Continuous R.uncurry →
      (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
      ∀ F : ι → Base τ × (ι → Time) → ℝ, (∀ i, Continuous (F i)) →
      (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) →
      (∀ i p, p.2 i = 0 → F i p < 0) → (∀ i p, p.2 i = 1 → 0 < F i p) →
      ∃ (p : Base τ × (ι → Time)) (a b : Time) (r s : ℝ),
        (∀ i, F i p = 0) ∧ Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  obtain ⟨ρ,hp,hs,he⟩ := essential_of_incompressible K h
  exact ⟨ρ,hp,hs,opposite_hits (ι := ι) K hp hs he⟩

end
end Tame.Ray.Box

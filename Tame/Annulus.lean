module

public import Tame.Separator

@[expose] public section

/-!
# Forcing two opposite counted hits

The sole knot-topological input in this step is the obstruction
`TubularEssential K ρ`. In particular, the annulus separation theorem
and both homotopies are proved here without contact finiteness.
-/
namespace Tame.Ray
open Set Annulus
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}

theorem marked_periodic (ef : ∀ d, f (topEdge d) = f (bottom d))
    (eR : ∀ d, R (topEdge d) = R (bottom d))
    {C : Set (Base τ × Time)} (d : Icc τ (1-τ))
    (eC : ∀ t, (topEdge d,t) ∈ C ↔ (bottom d,t) ∈ C) :
    bottom d ∈ marked K C R f ↔ topEdge d ∈ marked K C R f := by
  have eq (a : Time) : travel K (topEdge d,a) = travel K (bottom d,a) := by
    simpa [travel,topEdge,bottom,add_comm] using K.periodic a.val
  simp only [marked_iff K, ef, eR, eq, eC]

theorem overlap_of_essential (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (he : TubularEssential K ρ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d, R (topEdge d) = R (bottom d))
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (marks : MarkData K ρ σ f R) :
    ∃ z, z ∈ marked K (red τ) R f ∩ marked K (blue τ) R f := by
  by_contra dis
  have pos : 0 ≤ 1-2*τ := by linarith [m.tau_small]
  let height (y : Time) : Icc τ (1-τ) := ⟨τ+(1-2*τ)*y.val,
    le_add_of_nonneg_right (mul_nonneg pos y.property.1),
    by linarith [mul_le_of_le_one_right pos y.property.2]⟩
  have ch : Continuous height :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let base (p : Sq) : Base τ := (p.1,height p.2)
  have cb : Continuous base := continuous_fst.prodMk (ch.comp continuous_snd)
  let A := base ⁻¹' marked K (blue τ) R f ∪ {p : Sq | p.2 = 0}
  let B := base ⁻¹' marked K (red τ) R f ∪ {p : Sq | p.2 = 1}
  have ha : IsClosed A := (marks.blueClosed.preimage cb).union
    (isClosed_eq continuous_snd continuous_const)
  have hb : IsClosed B := (marks.redClosed.preimage cb).union
    (isClosed_eq continuous_snd continuous_const)
  have sa : Seam A := fun y => or_congr
    (marked_periodic K ef eR (C := blue τ) (height y) (fun _ => Iff.rfl)) Iff.rfl
  have sb : Seam B := fun y => or_congr
    (marked_periodic K ef eR (C := red τ) (height y) (fun _ => Iff.rfl)) Iff.rfl
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    rintro p (blueHit|lo) (redHit|hi)
    · exact dis ⟨base p,redHit,blueHit⟩
    · change p.2 = 1 at hi
      exact marks.blueRim (base p) (by simp [base,height,hi]; ring) blueHit
    · change p.2 = 0 at lo
      exact marks.redRim (base p) (by simp [base,height,lo]) redHit
    · exact zero_ne_one ((show p.2 = 0 from lo).symm.trans hi)
  obtain ⟨p,n,hn,γ,hγ⟩ := separator ha hb sa sb (fun _ => Or.inr rfl) (fun _ => Or.inr rfl) hd
  let a (t : Time) := (γ t).1
  let d (t : Time) := height (γ t).2
  have ea : a 1 = a 0 + n := by simp [a,shift]
  have ed : d 1 = d 0 := by simp [d,shift]
  apply hn
  apply no_winding K m hs he hf ef cR eR hclose marks γ.continuous.fst
    (ch.comp γ.continuous.snd) ea ed
  intro x hit
  exact hγ x (hit.elim (fun r => Or.inr (Or.inl r)) (fun b => Or.inl (Or.inl b)))

/-- Uniform counted-hits conclusion of the first lemma for a knot with
the tube obstruction. All choices are made before the perturbation. -/
theorem opposite_hits (hp : 0 < ρ) (hs : ρ < 1/10) (he : TubularEssential K ρ) :
    ∃ τ σ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : Base τ → ℝ → Space, Continuous R.uncurry →
      (∀ d, R (topEdge d) = R (bottom d)) →
      (∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ) →
      ∃ (z : Base τ) (a b : Time) (r s : ℝ), Gaps z a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R z r = travel K (z,a) ∧ R z s = travel K (z,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z s := by
  obtain ⟨τ,σ,f,m,hf,ef,all⟩ := annulus_data K hp hs
  refine ⟨τ,σ,m.tau_pos,m.tau_small,m.sigma_pos,?_⟩
  intro R cR eR hclose
  have marks := all R cR hclose
  obtain ⟨z,hz⟩ := overlap_of_essential K m hs he hf ef cR eR hclose marks
  obtain ⟨a,b,r,s,g,h,hr,hs',rest⟩ := marks.record z hz
  have zpos := (hf.bounds z).1.le
  exact ⟨z,a,b,r,s,g,h,⟨zpos.trans hr.1,hr.2⟩,⟨zpos.trans hs'.1,hs'.2⟩,rest⟩

end
end Tame.Ray

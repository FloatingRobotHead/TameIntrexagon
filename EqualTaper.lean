module

public import EqualTaperHeight

@[expose] public section

/-!
# Strict heights in a small neighborhood of a common interval

The two prescribed cuts bound a neighborhood of the original section.
The modified height has no other zero in that neighborhood on the knot.
It agrees with the original height outside, including the cuts.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {P I : Set Space} {ε : ℝ}

theorem taper (hi : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (pos : 0 < ε) {S : Set Space} (op : IsOpen S) (sub : I ⊆ S) :
    ∃ V : Set Space, IsOpen V ∧ I ⊆ V ∧ closure V ⊆ S ∧
      ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧ (∀ y ∈ I, r y = 0) ∧
        (∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0) ∧
        (∀ {t}, (∃ s > t, ∀ u ∈ Icc t s, K.curve u ∈ I) →
          ∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v)) ∧
        (∀ {t}, (∃ s < t, ∀ u ∈ Icc s t, K.curve u ∈ I) →
          ∀ᶠ v in 𝓝 t, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0) ∧
        (∀ y ∈ range K.curve, y ∉ V → r y = 0) ∧
        (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P) := by
  have zero (y) (hy : y ∈ I) : E.H y - E.d = 0 := by
    have h := hi.on_plane hy
    rw [E.plane] at h
    exact sub_eq_zero.mpr h
  by_cases full : ∀ x, K.curve x ∈ I
  · have cp : IsClosed P := by
      rw [E.plane]
      exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
    obtain ⟨V,ov,iv,cv⟩ := normal_exists_closure_subset (hi.isClosed cp) op sub
    have all : range K.curve ⊆ I := range_subset_iff.mpr full
    have h0 (t) := zero _ (full t)
    exact ⟨V,ov,iv,cv,fun _ => 0,continuous_const,fun _ => by simpa using pos,
      fun _ _ => rfl,fun _ _ h off => (off (all h)).elim,
      fun _ => Eventually.of_forall fun v => by simp [h0 v],
      fun _ => Eventually.of_forall fun v => by simp [h0 v],
      fun _ _ _ => rfl,fun _ _ h out => (out (iv (all h))).elim⟩
  push Not at full
  obtain ⟨x,hx⟩ := full
  obtain ⟨l,a,b,r,la,ab,br,rl,eq,small,L,R,hl,hr⟩ :=
    taper_cuts hi E ini term (show 0 < ε/4 by positivity) op sub hx
  obtain ⟨f,cf,bf,fi,nz,plus,minus,ext⟩ :=
    taper_height (E.H.continuous_of_finiteDimensional.sub continuous_const) zero
      la ab br rl eq L R pos hl hr
  obtain ⟨W,ow,iw,cw⟩ :=
    normal_exists_closure_subset (isCompact_Icc.image K.continuous).isClosed op small
  obtain ⟨V,ov,iv,into,rest,edge⟩ := taper_window K (la.trans (ab.trans br)) rl
  have off {y} (h : y ∈ range K.curve) (out : y ∉ V ∩ W) : y ∉ V :=
    fun hy => out ⟨hy,iw (image_mono Ioo_subset_Icc_self (into y hy h))⟩
  refine ⟨V ∩ W,ov.inter ow,?_,(closure_mono inter_subset_right).trans cw,
    f,cf,bf,fi,?_,plus,minus,fun y h out => ext _ (rest y h (off h out)),?_⟩
  · rw [eq]
    exact subset_inter (image_mono (show Icc a b ⊆ Ioo l r from
      fun _ h => ⟨la.trans_le h.1,h.2.trans_lt br⟩) |>.trans iv)
      ((image_mono (Icc_subset_Icc la.le br.le)).trans iw)
  · intro y hy h out
    obtain ⟨s,hs,rfl⟩ := into _ hy.1 h
    exact nz s (Ioo_subset_Icc_self hs) out
  intro y hy h out on
  rw [E.plane] at on
  rcases edge y (closure_mono inter_subset_left hy) h (off h out) with rfl | rfl
  · exact L.ne' (sub_eq_zero.mpr on)
  exact R.ne (sub_eq_zero.mpr on)

end
end Tame.Ray.Box.Common

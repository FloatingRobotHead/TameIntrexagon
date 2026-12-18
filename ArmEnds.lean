module

public import ArmEndSign

@[expose] public section

/-!
# The sign at the final end of each directed arm

For either traversal direction at least one sign must be available.
When a sign fails for both directions, the complementary closed
half-space contains a neighborhood of every point of the section.
-/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}

theorem arm_end_side (hp : IsClosed P) (eq : P = {x | H x = d})
    (sj : SectionInterval K P J) (rev : Bool)
    (f : ¬ ArmEnd K H d J rev) {t : ℝ} (ht : K.curve t ∈ J) :
    ∀ᶠ s in 𝓝 t, (if rev then t < s else s < t) → H (K.curve s) ≤ d := by
  have miss : ¬ Incoming K H d t rev := fun h => f (h.on_arm sj hp eq ht)
  rw [Incoming,Filter.Frequently,not_not] at miss
  exact miss.mono fun _ h l => le_of_not_gt fun pos => h ⟨l,pos⟩

private theorem neg_eq (eq : P = {x | H x = d}) : P = {x | (-H) x = -d} := by
  rw [eq]
  ext x
  simp

theorem arm_end_nonpos (hp : IsClosed P) (eq : P = {x | H x = d})
    (sj : SectionInterval K P J) (f : ¬ ArmEnd K H d J false)
    (b : ¬ ArmEnd K H d J true) :
    ∀ t, K.curve t ∈ J → ∀ᶠ s in 𝓝 t, H (K.curve s) ≤ d := by
  intro t ht
  filter_upwards [arm_end_side hp eq sj false f ht,arm_end_side hp eq sj true b ht] with s hf hb
  rcases lt_trichotomy s t with h|h|h
  · exact hf h
  · subst s
    have on := sj.on_plane ht
    rw [eq] at on
    exact le_of_eq on
  exact hb h

theorem arm_end_nonneg (hp : IsClosed P) (E : PlaneEquation P) (sj : SectionInterval K P J)
    (f : ¬ ArmEnd K (-E.H) (-E.d) J false) (b : ¬ ArmEnd K (-E.H) (-E.d) J true) :
    ∀ t, K.curve t ∈ J → ∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s) := by
  intro t ht
  simpa only [LinearMap.neg_apply, neg_le_neg_iff] using
    arm_end_nonpos hp (neg_eq E.plane) sj f b t ht

theorem arm_end_choice (hp : IsClosed P) (E : PlaneEquation P)
    (sj : SectionInterval K P J) (rev : Bool) :
    ArmEnd K E.H E.d J rev ∨ ArmEnd K (-E.H) (-E.d) J rev := by
  by_contra! bad
  have localFlat (t : ℝ) (ht : K.curve t ∈ J) :
      ∀ᶠ s in 𝓝 t, (if rev then t < s else s < t) → K.curve s ∈ P := by
    filter_upwards [arm_end_side hp E.plane sj rev bad.1 ht,
      arm_end_side hp (neg_eq E.plane) sj rev bad.2 ht] with s hf hb
    intro l
    rw [E.plane]
    exact le_antisymm (hf l) (neg_le_neg_iff.mp (hb l))
  apply bad.1
  intro x q y ord off hy
  exfalso
  have compact (u v : ℝ) : IsCompact (Icc u v ∩ K.curve ⁻¹' J) :=
    isCompact_Icc.inter_right ((sj.isClosed hp).preimage K.continuous)
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte] at ord localFlat
    obtain ⟨a,⟨⟨xa,ay⟩,ha⟩,least⟩ := (compact x y).exists_isLeast
      ⟨y,⟨(ord.1.trans ord.2.1).le,le_rfl⟩,hy⟩
    have lt : x < a := xa.lt_of_ne (fun e => off (e.symm ▸ ha))
    obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (localFlat a ha)
    obtain ⟨s,⟨xs,ls⟩,sa⟩ := exists_between (max_lt lt la) |>.imp fun _ ⟨h,h'⟩ =>
      And.intro (max_lt_iff.mp h) h'
    have inside : ∀ u ∈ uIcc a s, K.curve u ∈ P := by
      rw [uIcc_of_ge sa.le]
      intro u hu
      rcases hu.2.eq_or_lt with h|h
      · subst u; exact sj.on_plane ha
      exact sub (show u ∈ Ioo l r from ⟨ls.trans_le hu.1,h.trans ar⟩) h
    exact sa.not_ge (least (show s ∈ Icc x y ∩ K.curve ⁻¹' J from
      ⟨⟨xs.le,sa.le.trans ay⟩,sj.inside ha inside _ right_mem_uIcc⟩))
  · simp only [↓reduceIte] at ord localFlat
    obtain ⟨a,⟨⟨ya,ax⟩,ha⟩,last⟩ := (compact y x).exists_isGreatest
      ⟨y,⟨le_rfl,(ord.1.trans ord.2.1).le⟩,hy⟩
    have lt : a < x := ax.lt_of_ne (fun e => off (e ▸ ha))
    obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (localFlat a ha)
    obtain ⟨s,as',h⟩ := exists_between (lt_min lt ar)
    obtain ⟨sx,sr⟩ := lt_min_iff.mp h
    have inside : ∀ u ∈ uIcc a s, K.curve u ∈ P := by
      rw [uIcc_of_le as'.le]
      intro u hu
      rcases hu.1.eq_or_lt with h|h
      · subst u; exact sj.on_plane ha
      exact sub (show u ∈ Ioo l r from ⟨la.trans h,hu.2.trans_lt sr⟩) h
    exact as'.not_ge (last (show s ∈ Icc y x ∩ K.curve ⁻¹' J from
      ⟨⟨ya.trans as'.le,sx.le⟩,sj.inside ha inside _ right_mem_uIcc⟩))

end Tame.Ray.Box

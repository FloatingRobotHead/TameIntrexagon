module

public import ArmUnique

@[expose] public section

/-!
# The two fixed sections inside one turn of a lifted arm

When one end is outside a given section, any two positions on the
arm belonging to this section include the full subarc between them.
-/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space}

private theorem clipped {t u v : ℝ} (lo : t < u) (hi : u < t+1)
    (off : K.curve t ∉ J) (arc : ∀ s ∈ uIcc u v, K.curve s ∈ J) : v ∈ Ioo t (t+1) := by
  have prev : t ∉ uIcc u v := fun h => off (arc _ h)
  have next : t+1 ∉ uIcc u v := by
    intro h
    have ht := arc _ h
    rw [K.periodic] at ht
    exact off ht
  rw [mem_uIcc] at prev next
  exact ⟨lt_of_not_ge (fun bad => prev (Or.inr ⟨bad,lo.le⟩)),
    lt_of_not_ge (fun bad => next (Or.inl ⟨hi.le,bad⟩))⟩

theorem SectionInterval.in_turn (sj : SectionInterval K P J) (hp : IsClosed P)
    {x s y : ℝ} (off : K.curve x ∉ J) (hs : K.curve s ∈ J) (hy : K.curve y ∈ J)
    (sx : s ∈ Ioo x (x+1)) (yx : y ∈ Ioo x (x+1)) :
    ∀ u ∈ uIcc s y, K.curve u ∈ J := by
  obtain ⟨v,eq,arc⟩ := sj.lift_between hp hs hy
  have vx := clipped sx.1 sx.2 off arc
  have same : v = y := by
    rcases lt_trichotomy v y with h|h|h
    · exact (knot_distinct K h (by linarith [yx.2,vx.1]) eq).elim
    · exact h
    exact (knot_distinct K h (by linarith [vx.2,yx.1]) eq.symm).elim
  rwa [← same]

theorem SectionInterval.first_marker (sj : SectionInterval K P J) (hp : IsClosed P)
    (E : PlaneEquation P) (absent : ¬ ArmEnd K (-E.H) (-E.d) J false)
    {a b : ℝ} (ha : K.curve a ∈ J) (lt : b < a) (gap : ∀ s ∈ Ioo b a, K.curve s ∉ J) :
    ∃ᶠ s in 𝓝 a, s ∈ Ioo b a ∧ E.d < E.H (K.curve s) := by
  have eq : P = {x | (-E.H) x = -E.d} := by simp [E.plane]
  intro fail
  have ev := (lt_mem_nhds lt).and ((arm_end_side hp eq sj false absent ha).and fail)
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨u,lu,ua⟩ := exists_between la
  have flat : ∀ v ∈ uIcc a u, K.curve v ∈ P := by
    rw [uIcc_of_ge ua.le]
    intro v hv
    rcases hv.2.eq_or_lt with h|h
    · subst v; exact sj.on_plane ha
    obtain ⟨bv,nonneg,np⟩ := sub (show v ∈ Ioo l r from ⟨lu.trans_le hv.1,h.trans ar⟩)
    rw [E.plane]
    exact le_antisymm (le_of_not_gt (fun pos => np ⟨⟨bv,h⟩,pos⟩)) (neg_le_neg_iff.mp (nonneg h))
  have bu : b < u := (sub (show u ∈ Ioo l r from ⟨lu,ua.trans ar⟩)).1
  exact gap u ⟨bu,ua⟩ (sj.inside ha flat _ right_mem_uIcc)

theorem SectionInterval.last_marker (sj : SectionInterval K P J) (hp : IsClosed P)
    (E : PlaneEquation P) (absent : ¬ ArmEnd K (-E.H) (-E.d) J true)
    {a b : ℝ} (ha : K.curve a ∈ J) (lt : a < b) (gap : ∀ s ∈ Ioo a b, K.curve s ∉ J) :
    ∃ᶠ s in 𝓝 a, s ∈ Ioo a b ∧ E.d < E.H (K.curve s) := by
  have eq : P = {x | (-E.H) x = -E.d} := by simp [E.plane]
  intro fail
  have ev := (gt_mem_nhds lt).and ((arm_end_side hp eq sj true absent ha).and fail)
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨u,au,ur⟩ := exists_between ar
  have flat : ∀ v ∈ uIcc a u, K.curve v ∈ P := by
    rw [uIcc_of_le au.le]
    intro v hv
    rcases hv.1.eq_or_lt with h|h
    · subst v; exact sj.on_plane ha
    obtain ⟨vb,nonneg,np⟩ := sub (show v ∈ Ioo l r from ⟨la.trans h,hv.2.trans_lt ur⟩)
    rw [E.plane]
    exact le_antisymm (le_of_not_gt (fun pos => np ⟨⟨h,vb⟩,pos⟩)) (neg_le_neg_iff.mp (nonneg h))
  have ub : u < b := (sub (show u ∈ Ioo l r from ⟨la.trans au,ur⟩)).1
  exact gap u ⟨au,ub⟩ (sj.inside ha flat _ right_mem_uIcc)

end Tame.Ray.Box

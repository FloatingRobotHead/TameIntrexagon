module

public import ArmEnds

@[expose] public section

/-!
# Incompatible signs at opposite ends of a nontrivial interval

A nontrivial section has a planar segment on at least one side of
each lifted contact. Thus unique incoming signs in both directions
force local containment in one of the two closed half-spaces.
-/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space}

theorem SectionInterval.one_flat_side (sj : SectionInterval K P J)
    (hp : IsClosed P) {t : ℝ} (ht : K.curve t ∈ J) :
    (∀ᶠ s in 𝓝 t, s ≤ t → K.curve s ∈ J) ∨
    (∀ᶠ s in 𝓝 t, t ≤ s → K.curve s ∈ J) := by
  have other : ∃ y, K.curve y ∈ J ∧ K.curve y ≠ K.curve t := by
    by_contra! all
    obtain ⟨u,_,_,eq,non⟩ := sj
    have same (x) (hx : x ∈ J) : x = K.curve t := by
      have inK : x ∈ range K.curve := (connectedComponentIn_subset (range K.curve ∩ P) _ (eq ▸ hx)).1
      obtain ⟨y,rfl⟩ := inK
      exact all y hx
    exact non fun x hx y hy => (same x hx).trans (same y hy).symm
  obtain ⟨y,hy,diff⟩ := other
  obtain ⟨s,eq,arc⟩ := sj.lift_between hp ht hy
  have ne : s ≠ t := fun e => diff (eq.symm.trans (congrArg _ e))
  rcases ne.lt_or_gt with left|right
  · left
    rw [uIcc_of_ge left.le] at arc
    exact (lt_mem_nhds left).mono fun _ h h' => arc _ ⟨h.le,h'⟩
  right
  rw [uIcc_of_le right.le] at arc
  exact (gt_mem_nhds right).mono fun _ h h' => arc _ ⟨h',h.le⟩

theorem arm_end_local (hp : IsClosed P) (E : PlaneEquation P) (sj : SectionInterval K P J)
    (each : ∀ rev, ¬ ArmEnd K E.H E.d J rev ∨ ¬ ArmEnd K (-E.H) (-E.d) J rev) :
    ∀ t, K.curve t ∈ J →
      (∀ᶠ s in 𝓝 t, E.H (K.curve s) ≤ E.d) ∨ (∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s)) := by
  intro t ht
  have on {s} (hs : K.curve s ∈ J) : E.H (K.curve s) = E.d := by
    have a := sj.on_plane hs
    rw [E.plane] at a
    exact a
  have same : P = {x | (-E.H) x = -E.d} := by simp [E.plane]
  rcases sj.one_flat_side hp ht with l|r
  · rcases each true with f|f
    · left
      filter_upwards [l,arm_end_side hp E.plane sj true f ht] with s h h'
      exact (le_or_gt s t).elim (fun le => (on (h le)).le) fun lt => h' lt
    right
    filter_upwards [l,arm_end_side hp same sj true f ht] with s h h'
    exact (le_or_gt s t).elim (fun le => (on (h le)).ge) fun lt => neg_le_neg_iff.mp (h' lt)
  rcases each false with f|f
  · left
    filter_upwards [r,arm_end_side hp E.plane sj false f ht] with s h h'
    exact (le_or_gt t s).elim (fun le => (on (h le)).le) fun lt => h' lt
  right
  filter_upwards [r,arm_end_side hp same sj false f ht] with s h h'
  exact (le_or_gt t s).elim (fun le => (on (h le)).ge) fun lt => neg_le_neg_iff.mp (h' lt)

theorem arm_end_both_sides (hp : IsClosed P) (E : PlaneEquation P)
    (sj : SectionInterval K P J)
    (notPos : ¬ (ArmEnd K E.H E.d J false ∧ ArmEnd K E.H E.d J true))
    (notNeg : ¬ (ArmEnd K (-E.H) (-E.d) J false ∧ ArmEnd K (-E.H) (-E.d) J true)) :
    ((ArmEnd K E.H E.d J false ∧ ArmEnd K (-E.H) (-E.d) J true ∧
        ¬ ArmEnd K (-E.H) (-E.d) J false ∧ ¬ ArmEnd K E.H E.d J true) ∨
     (ArmEnd K (-E.H) (-E.d) J false ∧ ArmEnd K E.H E.d J true ∧
        ¬ ArmEnd K E.H E.d J false ∧ ¬ ArmEnd K (-E.H) (-E.d) J true)) ∧
    ∀ t, K.curve t ∈ J →
      (∀ᶠ s in 𝓝 t, E.H (K.curve s) ≤ E.d) ∨ (∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s)) := by
  rcases arm_end_choice hp E sj false with p|n
  · have nt := fun t => notPos ⟨p,t⟩
    have m := (arm_end_choice hp E sj true).resolve_left nt
    have nf := fun f => notNeg ⟨f,m⟩
    refine ⟨Or.inl ⟨p,m,nf,nt⟩,arm_end_local hp E sj ?_⟩
    rintro (_|_)
    · exact Or.inr nf
    exact Or.inl nt
  have nt := fun t => notNeg ⟨n,t⟩
  have m := (arm_end_choice hp E sj true).resolve_right nt
  have nf := fun f => notPos ⟨f,m⟩
  refine ⟨Or.inr ⟨n,m,nf,nt⟩,arm_end_local hp E sj ?_⟩
  rintro (_|_)
  · exact Or.inl nf
  exact Or.inr nt

end Tame.Ray.Box

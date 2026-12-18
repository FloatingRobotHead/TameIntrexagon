module

public import Tame.ThinFrames

@[expose] public section

/-! Uniform approximation of a path in a space where the allowed set
is dense and each ball can be traversed inside that set. The parameter
is preserved up to the given uniform tolerance. -/
namespace Tame
open Set Metric Topology
noncomputable section

variable {E : Type*} [MetricSpace E]

theorem path_approximation (D : Set E) (dense : Dense D)
    (localJoin : ∀ x r, ∀ a ∈ ball x r ∩ D, ∀ b ∈ ball x r ∩ D,
      JoinedIn (ball x r ∩ D) a b) (f : C(Time,E)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : C(Time,E), dist g f < ε ∧ ∀ t, g t ∈ D := by
  let V (i : Time) := f ⁻¹' ball (f i) (ε/4)
  have op (i) : IsOpen (V i) := isOpen_ball.preimage f.continuous
  have cv : univ ⊆ ⋃ i, V i := by
    intro i _
    exact mem_iUnion.mpr ⟨i,mem_ball_self (show (0:ℝ) < ε/4 by positivity)⟩
  obtain ⟨t,t0,mono,⟨n,hn⟩,cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op cv
  choose q near good using fun u : Time =>
    Metric.dense_iff.mp dense (f u) (ε/4) (by positivity)
  have goal (m : ℕ) : ∃ g : Time → E, Continuous g ∧ g (t m) = q (t m) ∧
      ∀ u ≤ t m, dist (g u) (f u) < ε ∧ g u ∈ D := by
    induction m with
    | zero =>
      refine ⟨fun _ => q 0,continuous_const,by rw [t0],?_⟩
      intro u le
      rw [t0] at le
      have eq : u = 0 := le_antisymm le (unitInterval.nonneg u)
      subst u
      exact ⟨(near _).trans (show ε/4 < ε by linarith),good _⟩
    | succ m ih =>
      obtain ⟨g,cg,eg,bg⟩ := ih
      have le := mono (Nat.le_succ m)
      rcases le.eq_or_lt with e|lt
      · rw [← e]
        exact ⟨g,cg,eg,bg⟩
      obtain ⟨i,hi⟩ := cover m
      have close (u : Time) (hu : u ∈ Icc (t m) (t (m+1))) :
          dist (f u) (f i) < ε/4 := hi hu
      have mem (u) (hu : u ∈ Icc (t m) (t (m+1))) :
          q u ∈ ball (f i) (ε/2) ∩ D :=
        ⟨(dist_triangle _ (f u) _).trans_lt (by
          change dist (q u) (f u) + dist (f u) (f i) < ε/2
          linarith [mem_ball.mp (near u),close u hu]),good _⟩
      obtain ⟨γ,inside⟩ := localJoin (f i) (ε/2) _ (mem _ ⟨le_rfl,le⟩) _ (mem _ ⟨le,le_rfl⟩)
      let a (u : Time) := (u.val - (t m).val) / ((t (m+1)).val - (t m).val)
      have ca : Continuous a := (continuous_subtype_val.sub continuous_const).div_const _
      have first : a (t m) = 0 := by simp [a]
      have last : a (t (m+1)) = 1 := div_self (sub_ne_zero.mpr (ne_of_gt lt))
      let k (u : Time) := if u ≤ t m then g u else γ.extend (a u)
      have ck : Continuous k := cg.if_le (γ.continuous_extend.comp ca)
        continuous_id continuous_const (by
          intro u e
          change u = t m at e
          subst u
          simp [first,eg])
      refine ⟨k,ck,by simp [k,not_le.mpr lt,last],?_⟩
      intro u up
      unfold k
      split_ifs with h
      · exact bg u h
      have sub : range γ.extend ⊆ ball (f i) (ε/2) ∩ D := by
        rw [Path.extend_range]
        exact range_subset_iff.mpr inside
      obtain ⟨bound,ok⟩ := sub (mem_range_self (a u))
      rw [mem_ball] at bound
      have b := close u ⟨(not_le.mp h).le,up⟩
      rw [dist_comm] at b
      exact ⟨(dist_triangle _ (f i) _).trans_lt (by linarith),ok⟩
  obtain ⟨g,cg,_,bg⟩ := goal n
  rw [hn n le_rfl] at bg
  exact ⟨⟨g,cg⟩,(ContinuousMap.dist_lt_iff he).mpr (fun u => (bg u u.property.2).1),
    fun u => (bg u u.property.2).2⟩

end
end Tame

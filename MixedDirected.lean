module

public import MixedGap
public import ReadSigns

@[expose] public section

/-! Read a mixed arm as an increasing parameter interval, even if the
actual curve parameter is decreasing along this arm. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

def orientTime (rev : Bool) (x : ℝ) : ℝ := if rev then -x else x

theorem Gap.reverse {h : ℝ → ℝ} {a b : ℝ} (g : Gap h a b) :
    Gap (fun t => - h (-t)) (-b) (-a) := by
  refine ⟨(g.cont.comp continuous_neg).neg, neg_lt_neg g.lt,?_,?_,?_,?_⟩
  · have cv : Tendsto (fun t : ℝ => -t) (𝓝 (-b)) (𝓝 b) := by
      simpa using (continuous_neg.tendsto (-b))
    filter_upwards [cv.eventually g.right] with x hx
    intro le
    rw [hx (by linarith), neg_zero]
  · have cv : Tendsto (fun t : ℝ => -t) (𝓝 (-a)) (𝓝 a) := by
      simpa using (continuous_neg.tendsto (-a))
    filter_upwards [cv.eventually g.left] with x hx
    intro le
    rw [hx (by linarith), neg_zero]
  · intro bad
    have cv : Tendsto (fun t : ℝ => -t) (𝓝 b) (𝓝 (-b)) := continuous_neg.tendsto b
    obtain ⟨x,⟨hx,gt⟩,no⟩ := (g.positive.and_eventually (cv.eventually bad)).exists
    apply no
    exact ⟨⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩, by simpa using gt⟩
  intro bad
  have cv : Tendsto (fun t : ℝ => -t) (𝓝 a) (𝓝 (-a)) := continuous_neg.tendsto a
  obtain ⟨x,⟨hx,lt⟩,no⟩ := (g.negative.and_eventually (cv.eventually bad)).exists
  apply no
  exact ⟨⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩, by simpa using lt⟩

variable {K : Knot} {P I J : Set Space} {x y : ℝ}

theorem gap_on_arm (hp : IsClosed P) (E : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) (ne : I ≠ J)
    (rev : Bool) (hi : ¬ ArmEnd K E.H E.d I (!rev))
    (hj : ¬ ArmEnd K (-E.H) (-E.d) J rev)
    (hx : K.curve x ∈ I) (hy : K.curve y ∈ J)
    (turn : if rev then y < x ∧ x < y+1 else x < y ∧ y < x+1) :
    ∃ a b : ℝ, ((x ≤ a ∧ a < b ∧ b ≤ y) ∨ (y ≤ b ∧ b < a ∧ a ≤ x)) ∧
      (∀ t ∈ uIcc x a, K.curve t ∈ I) ∧ (∀ t ∈ uIcc b y, K.curve t ∈ J) ∧
      (∀ t ∈ uIoo a b, K.curve t ∉ I ∧ K.curve t ∉ J) ∧
      Gap (fun t => E.H (K.curve (orientTime rev t)) - E.d)
        (orientTime rev a) (orientTime rev b) := by
  have hi' : ¬ ArmEnd K (-E.flip.H) (-E.flip.d) I (!rev) := by
    simpa only [PlaneEquation.flip,neg_neg] using hi
  obtain ⟨a,b,ord,init,tail,gap,neg,pos⟩ := arm_boundary hp E.flip E si sj ne rev hi' hj hx hy turn
  have ha := init a right_mem_uIcc
  have hb := tail b left_mem_uIcc
  refine ⟨a,b,ord,init,tail,gap,?_⟩
  cases rev
  · have ab : a < b := by
      rcases ord with o|⟨yb,ba,ax⟩
      · exact o.2.1
      exact ((yb.trans_lt (ba.trans_le ax)).not_ge turn.1.le).elim
    rw [uIoo_of_lt ab] at neg pos
    exact gap_of_markers hp E si sj ab ha hb
      (neg.mono fun _ h => ⟨h.1,neg_lt_neg_iff.mp h.2⟩) pos
  have ba : b < a := by
    rcases ord with ⟨xa,ab,by'⟩|o
    · exact ((xa.trans_lt (ab.trans_le by')).not_ge turn.1.le).elim
    exact o.2.1
  rw [uIoo_of_gt ba] at neg pos
  have g := gap_of_markers hp E.flip sj si ba hb ha
    (pos.mono fun _ h => ⟨h.1,neg_lt_neg h.2⟩) neg
  simpa only [PlaneEquation.flip,LinearMap.neg_apply,neg_sub_neg,neg_sub,orientTime,↓reduceIte]
    using g.reverse

end
end Tame.Ray.Box.Mixed

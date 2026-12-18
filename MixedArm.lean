module

public import MixedConflict

@[expose] public section

/-!
# The single possible conflict on a mixed arm

The interval of conflict is independent of the request sets. A cut
at an arbitrarily close positive marker makes a continuous sign on the
full contact set. Every unmet request and every mismatch with a side
admitted within the arm is confined between the last contact and the cut.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {a b n p : ℝ} {h : ℝ → ℝ} {N P : Set ℝ}

def Localized (h : ℝ → ℝ) (a b : ℝ) (N P : Set ℝ) (p s : ℝ) : Prop :=
  s ∈ Ioo p b ∧ 0 < h s ∧ Signs (contacts h a b) (cut s) ∧
  (∀ x ∈ N, cut s x = -1) ∧ (∀ x ∈ P, cut s x ≠ 1 → x ∈ Icc p s) ∧
  (∀ x ∈ contacts h a b, (∃ᶠ y in 𝓝 x, y ∈ Icc a b ∧ h y < 0) → cut s x = -1) ∧
  (∀ x ∈ contacts h a b, (∃ᶠ y in 𝓝 x, y ∈ Icc a b ∧ 0 < h y) →
    cut s x ≠ 1 → x ∈ Icc p s)

namespace Conflict
variable (c : Conflict h a b N P n p)
include c

theorem only_left {x : ℝ} (neg : ∃ᶠ y in 𝓝 x, y ∈ Icc a b ∧ h y < 0) : x ≤ n := by
  by_contra! lt
  obtain ⟨y,⟨hy,low⟩,ny⟩ := (neg.and_eventually (lt_mem_nhds lt)).exists
  exact low.not_ge (c.after y ⟨ny.le,hy.2⟩)

theorem only_right {x : ℝ} (pos : ∃ᶠ y in 𝓝 x, y ∈ Icc a b ∧ 0 < h y) : p ≤ x := by
  by_contra! lt
  obtain ⟨y,⟨hy,high⟩,yp⟩ := (pos.and_eventually (gt_mem_nhds lt)).exists
  exact high.not_ge (c.before y ⟨hy.1,yp.le⟩)

theorem negative_at_left : ∃ᶠ y in 𝓝 n, y ∈ Icc a b ∧ h y < 0 := by
  have nb := c.interior.2.1.trans_lt c.interior.2.2
  exact c.left.mono fun _ z => ⟨⟨z.1.1.le,(z.1.2.trans nb).le⟩,z.2⟩

theorem positive_at_right : ∃ᶠ y in 𝓝 p, y ∈ Icc a b ∧ 0 < h y := by
  have ap := c.interior.1.trans_le c.interior.2.1
  exact c.right.mono fun _ z => ⟨⟨(ap.trans z.1.1).le,z.1.2.le⟩,z.2⟩

/-- The two limiting times depend only on the height function along
the fixed arm, even if the active request sets change with the test. -/
theorem fixed {N' P' : Set ℝ} {n' p' : ℝ} (other : Conflict h a b N' P' n' p') :
    n = n' ∧ p = p' :=
  ⟨le_antisymm (other.only_left c.negative_at_left) (c.only_left other.negative_at_left),
    le_antisymm (c.only_right other.positive_at_right) (other.only_right c.positive_at_right)⟩

theorem localized (U : Set ℝ) (hu : U ∈ 𝓝 p) :
    ∃ s ∈ U, Localized h a b N P p s := by
  obtain ⟨s,⟨hs,pos⟩,su⟩ := (c.right.and_eventually (eventually_mem_set.mpr hu)).exists
  have ns := c.interior.2.1.trans hs.1.le
  have mis {x} (h : cut s x ≠ 1) : x ≤ s := le_of_not_gt fun lt => h (if_neg lt.not_ge)
  exact ⟨s,su,hs,pos,cut_signs pos.ne',
    fun x hx => if_pos ((c.greatest.2 hx).trans ns),
    fun x hx h' => ⟨c.least.2 hx,mis h'⟩,
    fun x _ neg => if_pos ((c.only_left neg).trans ns),
    fun x _ above h' => ⟨c.only_right above,mis h'⟩⟩

end Conflict

/-- Either a single continuous sign satisfies every request, or a unique
flat interval carries the conflict and all errors can be confined to
an arbitrarily short extension of its right endpoint. -/
theorem Requests.alternatives (R : Requests h a b N P) :
    Selector (contacts h a b) N P ∨
    ∃ n p, Conflict h a b N P n p ∧
      connectedComponentIn (contacts h a b) n = Icc n p ∧
      (∀ m ∈ N, ∀ q ∈ P, q ∈ connectedComponentIn (contacts h a b) m → m = n ∧ q = p) ∧
      (∀ N' P' n' p', Conflict h a b N' P' n' p' → n = n' ∧ p = p') ∧
      ∀ U ∈ 𝓝 p, ∃ s ∈ U, Localized h a b N P p s := by
  by_cases ok : Selector (contacts h a b) N P
  · exact Or.inl ok
  obtain ⟨n,p,c⟩ := R.conflict ok
  exact Or.inr ⟨n,p,c,c.component,fun _ hm _ hq => c.unique hm hq,
    fun _ _ _ _ => c.fixed,c.localized⟩

end
end Tame.Ray.Box.Mixed

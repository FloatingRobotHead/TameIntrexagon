module

public import MixedBase

@[expose] public section

/-! When no selector exists, there is exactly one pair of opposite
requests in a common connected component. Its two parameters are the
first and last points of that component. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology

structure Conflict (h : ℝ → ℝ) (a b : ℝ) (N P : Set ℝ) (n p : ℝ) : Prop where
  greatest : IsGreatest N n
  least : IsLeast P p
  interior : a < n ∧ n ≤ p ∧ p < b
  flat : Icc n p ⊆ contacts h a b
  before : ∀ x ∈ Icc a p, h x ≤ 0
  after : ∀ x ∈ Icc n b, 0 ≤ h x
  left : ∃ᶠ x in 𝓝 n, x ∈ Ioo a n ∧ h x < 0
  right : ∃ᶠ x in 𝓝 p, x ∈ Ioo p b ∧ 0 < h x

variable {a b n p : ℝ} {h : ℝ → ℝ} {N P : Set ℝ}

theorem Requests.conflict (R : Requests h a b N P)
    (bad : ¬ Selector (contacts h a b) N P) :
    ∃ n p, Conflict h a b N P n p := by
  obtain ⟨n,p,hn,hp,np,flat⟩ := R.obstruction bad
  obtain ⟨_,neg,negB⟩ := R.negative _ hn.1
  obtain ⟨_,pos,posA⟩ := R.positive _ hp.1
  have before (x) (hx : x ∈ Icc a p) : h x ≤ 0 := by
    rcases le_total x n with xn|nx
    · exact negB x ⟨hx.1,xn⟩
    exact (flat ⟨nx,hx.2⟩).2.le
  have after (x) (hx : x ∈ Icc n b) : 0 ≤ h x := by
    rcases le_total p x with px|xp
    · exact posA x ⟨px,hx.2⟩
    exact (flat ⟨hx.1,xp⟩).2.ge
  have l : ∃ᶠ x in 𝓝 n, x ∈ Ico a n ∧ h x < 0 := by
    exact neg.mono fun x hx => ⟨⟨hx.1.1,lt_of_not_ge fun bad =>
      hx.2.not_ge (after x ⟨bad,hx.1.2⟩)⟩,hx.2⟩
  have r : ∃ᶠ x in 𝓝 p, x ∈ Ioc p b ∧ 0 < h x := by
    exact pos.mono fun x hx => ⟨⟨lt_of_not_ge fun bad =>
      hx.2.not_ge (before x ⟨hx.1.1,bad⟩),hx.1.2⟩,hx.2⟩
  obtain ⟨_,⟨ax,xn⟩,_⟩ := l.exists
  obtain ⟨_,⟨py,yb⟩,_⟩ := r.exists
  have an := ax.trans_lt xn
  have pb := py.trans_le yb
  exact ⟨n,p,hn,hp,⟨an,np,pb⟩,flat,before,after,
    (l.and_eventually (lt_mem_nhds an)).mono (fun _ z => ⟨⟨z.2,z.1.1.2⟩,z.1.2⟩),
    (r.and_eventually (gt_mem_nhds pb)).mono (fun _ z => ⟨⟨z.1.1.1,z.2⟩,z.1.2⟩)⟩

namespace Conflict
variable (c : Conflict h a b N P n p)
include c

theorem component : connectedComponentIn (contacts h a b) n = Icc n p := by
  have np := c.interior.2.1
  have all := isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr np) c.flat
  refine Subset.antisymm ?_ all
  intro x hx
  have ord : OrdConnected (connectedComponentIn (contacts h a b) n) :=
    isPreconnected_connectedComponentIn.ordConnected
  have sub := connectedComponentIn_subset (contacts h a b) n
  constructor
  · by_contra! xn
    obtain ⟨t,⟨pos,neg⟩,xt⟩ := (c.left.and_eventually (lt_mem_nhds xn)).exists
    have zero := sub (ord.out hx (all (left_mem_Icc.mpr np)) (show t ∈ Icc x n from ⟨xt.le,pos.2.le⟩))
    exact neg.ne zero.2
  by_contra! px
  obtain ⟨t,⟨pos,up⟩,tx⟩ := (c.right.and_eventually (gt_mem_nhds px)).exists
  have zero := sub (ord.out (all (right_mem_Icc.mpr np)) hx (show t ∈ Icc p x from ⟨pos.1.le,tx.le⟩))
  exact up.ne' zero.2

theorem unique {m q} (hm : m ∈ N) (hq : q ∈ P)
    (meet : q ∈ connectedComponentIn (contacts h a b) m) : m = n ∧ q = p := by
  have mn := c.greatest.2 hm
  have pq := c.least.2 hq
  have mm : m ∈ connectedComponentIn (contacts h a b) m :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,meet⟩)
  have mid := isPreconnected_connectedComponentIn.ordConnected.out mm meet
    (show n ∈ Icc m q from ⟨mn,c.interior.2.1.trans pq⟩)
  rw [connectedComponentIn_eq mid,c.component] at mm meet
  exact ⟨le_antisymm mn mm.1,le_antisymm meet.2 pq⟩

theorem no_selector : ¬ Selector (contacts h a b) N P := by
  intro sel
  exact selector_no_overlap sel c.greatest.1 c.least.1
    (c.flat (left_mem_Icc.mpr c.interior.2.1))
    (by rw [c.component]; exact right_mem_Icc.mpr c.interior.2.1)

end Conflict
end Tame.Ray.Box.Mixed

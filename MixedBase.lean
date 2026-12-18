module

public import ArmBoundary

@[expose] public section

/-!
# Sign requests on an arm cut out by a plane

Use increasing real parameters along the arm, reversing the parameter
first for the blue arm if necessary. A negative request at n forbids
positive markers before n. A positive request at p forbids negative
markers after p. These two restrictions order the request sets.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

def contacts (h : ℝ → ℝ) (a b : ℝ) := {x | x ∈ Icc a b ∧ h x = 0}

def Signs (C : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f C ∧ ∀ t ∈ C, f t = -1 ∨ f t = 1

def Selector (C N P : Set ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Signs C f ∧ (∀ n ∈ N, f n = -1) ∧ (∀ p ∈ P, f p = 1)

structure Requests (h : ℝ → ℝ) (a b : ℝ) (N P : Set ℝ) : Prop where
  cont : Continuous h
  compactNeg : IsCompact N
  compactPos : IsCompact P
  negative : ∀ n ∈ N, n ∈ contacts h a b ∧
    (∃ᶠ x in 𝓝 n, x ∈ Icc a b ∧ h x < 0) ∧ ∀ x ∈ Icc a n, h x ≤ 0
  positive : ∀ p ∈ P, p ∈ contacts h a b ∧
    (∃ᶠ x in 𝓝 p, x ∈ Icc a b ∧ 0 < h x) ∧ ∀ x ∈ Icc p b, 0 ≤ h x

variable {a b n p : ℝ} {h : ℝ → ℝ} {N P : Set ℝ}

def cut (s x : ℝ) : ℝ := if x ≤ s then -1 else 1

theorem cut_signs {s : ℝ} (away : h s ≠ 0) : Signs (contacts h a b) (cut s) := by
  constructor
  · intro x hx
    have ne : x ≠ s := fun e => away (e ▸ hx.2)
    apply ContinuousAt.continuousWithinAt
    change Tendsto (cut s) (𝓝 x) (𝓝 (cut s x))
    refine tendsto_const_nhds.congr' ?_
    rcases ne.lt_or_gt with lt|gt
    · filter_upwards [gt_mem_nhds lt] with y hy
      exact (if_pos lt.le).trans (if_pos hy.le).symm
    filter_upwards [lt_mem_nhds gt] with y hy
    exact (if_neg gt.not_ge).trans (if_neg hy.not_ge).symm
  intro t _
  by_cases h : t ≤ s
  · exact Or.inl (if_pos h)
  exact Or.inr (if_neg h)

theorem selector_no_overlap {C : Set ℝ} (sel : Selector C N P)
    (hn : n ∈ N) (hp : p ∈ P) (nt : n ∈ C)
    (same : p ∈ connectedComponentIn C n) : False := by
  obtain ⟨f,⟨cf,sign⟩,neg,pos⟩ := sel
  have sub := connectedComponentIn_subset C n
  have hit : (0 : ℝ) ∈ f '' connectedComponentIn C n := by
    apply isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn nt) same (cf.mono sub)
    rw [neg _ hn,pos _ hp]
    exact ⟨by norm_num,zero_le_one⟩
  obtain ⟨t,ht,zero⟩ := hit
  rcases sign _ (sub ht) with m|m <;> linarith

theorem Requests.compact (R : Requests h a b N P) : IsCompact (contacts h a b) :=
  isCompact_Icc.inter_right (isClosed_eq R.cont continuous_const)

theorem Requests.ordered (R : Requests h a b N P) (hn : n ∈ N) (hp : p ∈ P) : n ≤ p := by
  by_contra! pn
  obtain ⟨x,⟨range,neg⟩,px⟩ := ((R.negative _ hn).2.1.and_eventually (lt_mem_nhds pn)).exists
  exact neg.not_ge ((R.positive _ hp).2.2 x ⟨px.le,range.2⟩)

theorem Requests.choose_cut (_R : Requests h a b N P) (hn : IsGreatest N n)
    (hp : IsLeast P p) {s : ℝ} (ns : n < s) (sp : s < p) (away : h s ≠ 0) :
    Selector (contacts h a b) N P := by
  exact ⟨cut s,cut_signs away,fun _ hx => if_pos ((hn.2 hx).trans ns.le),
    fun _ hy => if_neg (sp.trans_le (hp.2 hy)).not_ge⟩

/-- If a sign cannot be chosen, the extremal requests delimit a flat
interval. Either endpoint can equal the other. -/
theorem Requests.obstruction (R : Requests h a b N P)
    (bad : ¬ Selector (contacts h a b) N P) :
    ∃ n p, IsGreatest N n ∧ IsLeast P p ∧ n ≤ p ∧ Icc n p ⊆ contacts h a b := by
  have vn : N.Nonempty := by
    by_contra none
    exact bad ⟨fun _ => 1,⟨continuousOn_const,fun _ _ => Or.inr rfl⟩,
      fun _ h => (none ⟨_,h⟩).elim,fun _ _ => rfl⟩
  have vp : P.Nonempty := by
    by_contra none
    exact bad ⟨fun _ => -1,⟨continuousOn_const,fun _ _ => Or.inl rfl⟩,
      fun _ _ => rfl,fun _ h => (none ⟨_,h⟩).elim⟩
  obtain ⟨n,hn⟩ := R.compactNeg.exists_isGreatest vn
  obtain ⟨p,hp⟩ := R.compactPos.exists_isLeast vp
  have left := (R.negative n hn.1).1
  have right := (R.positive p hp.1).1
  refine ⟨n,p,hn,hp,R.ordered hn.1 hp.1,?_⟩
  intro s hs
  refine ⟨⟨left.1.1.trans hs.1,hs.2.trans right.1.2⟩,?_⟩
  rcases hs.1.eq_or_lt with e|ns
  · exact e ▸ left.2
  rcases hs.2.eq_or_lt with e|sp
  · exact e.symm ▸ right.2
  exact by_contra fun away => bad (R.choose_cut hn hp ns sp away)

theorem Requests.selector_iff (R : Requests h a b N P) :
    Selector (contacts h a b) N P ↔
    ∀ n ∈ N, ∀ p ∈ P, p ∉ connectedComponentIn (contacts h a b) n := by
  constructor
  · exact fun h _ hn _ hp => selector_no_overlap h hn hp (R.negative _ hn).1
  intro avoid
  by_contra bad
  obtain ⟨n,p,hn,hp,np,sub⟩ := R.obstruction bad
  exact avoid _ hn.1 _ hp.1 (isPreconnected_Icc.subset_connectedComponentIn
    (left_mem_Icc.mpr np) sub (right_mem_Icc.mpr np))

end
end Tame.Ray.Box.Mixed

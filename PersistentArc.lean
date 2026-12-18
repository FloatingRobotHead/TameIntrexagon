module

public import ExactComponent

@[expose] public section

/-!
# One fixed interval for the whole family

The two signs are requested on a single component independent of
all scale parameters. One and the same cut, arbitrarily close to
the positive end, localizes all failures for every qualifying test.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

structure Persistent (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (x y s t : ℝ) : Prop where
  mixed : MixedEnds A E rev
  arm : FixedArm A E rev x y
  interior : x < s ∧ s ≤ t ∧ t < y
  before : ∀ u ∈ Icc x t, height K E rev u ≤ 0
  after : ∀ u ∈ Icc s y, 0 ≤ height K E rev u
  negative : ∃ᶠ u in 𝓝 s, u ∈ Ioo x s ∧ height K E rev u < 0
  positive : ∃ᶠ u in 𝓝 t, u ∈ Ioo t y ∧ 0 < height K E rev u
  whole_section : connectedComponentIn (range K.curve ∩ A.P) (point K rev s) =
    point K rev '' Icc s t
  third : point K rev s ∈ range K.curve ∩ A.P ∧ point K rev s ∉ A.I ∧ point K rev s ∉ A.J
  exact_hits : ∀ m, A.Ready m → ∀ n, ∀ᶠ k in atTop, Forced A E rev x y s t m n k ∧
    connectedComponentIn (A.allHits rev m n k) (point K rev s) = point K rev '' Icc s t
  unique : ∀ N P u v, Conflict (height K E rev) x y N P u v → s = u ∧ t = v
  localize : ∀ U ∈ 𝓝 t, ∃ r ∈ U, ∀ N P, Conflict (height K E rev) x y N P s t →
    Localized (height K E rev) x y N P t r

theorem FixedArm.persistent (arm : FixedArm A E rev x y) (seam : A.Seamed)
    (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K) :
    ∃ s t, Persistent A E rev x y s t := by
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨k,s,t,w⟩ := (arm.tail seam mix no hm 0).exists
  have c := w.conflict
  have mid := c.interior
  have sx := left_mem_Icc.mpr mid.2.1
  refine ⟨s,t,mix,arm,mid,c.before,c.after,c.left,c.right,w.component,
    ⟨A.hits_on rev (w.full s sx) E,arm.outside _ ⟨mid.1,mid.2.1.trans_lt mid.2.2⟩⟩,
    ?_,fun _ _ _ _ h => c.fixed h,?_⟩
  · intro l ready n
    filter_upwards [arm.tail seam mix no ready n] with j h
    obtain ⟨u,v,other⟩ := h
    obtain ⟨rfl,rfl⟩ := c.fixed other.conflict
    exact ⟨other,other.hit_component⟩
  intro U hu
  obtain ⟨r,hr,loc⟩ := c.localized U hu
  refine ⟨r,hr,?_⟩
  intro N P h
  obtain ⟨rr,sign,cutok,_,_,neg,pos⟩ := loc
  refine ⟨rr,sign,cutok,?_,?_,neg,pos⟩
  · exact fun _ hn => if_pos ((h.greatest.2 hn).trans (mid.2.1.trans rr.1.le))
  exact fun _ hp miss => ⟨h.least.2 hp,le_of_not_gt fun lt => miss (if_neg lt.not_ge)⟩

theorem persistent_of_distinct (A : ScaleArray K L) (seam : A.Seamed)
    (no : ¬ HasTrefoilHexagon K) (ne : A.I ≠ A.J) :
    ∃ (E : PlaneEquation A.P) (rev : Bool) (x y s t : ℝ), Persistent A E rev x y s t := by
  obtain ⟨E,rev,mix⟩ := A.mixed_ends no ne
  obtain ⟨x,y,arm⟩ := mix.fixed_arm no
  exact ⟨E,rev,x,y,arm.persistent seam mix no⟩

end
end Tame.Ray.Box.Mixed

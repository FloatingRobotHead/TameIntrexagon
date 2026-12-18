module

public import GlobalPin
public import TwoIntervals
public import BoundaryLimit
public import LinkedTests

@[expose] public section

/-!
# Two fixed intervals on the original knot

All levels in the positive open-at-zero square are attained. One plane
and two section intervals are chosen before the lower cutoff, and one
chart works for the whole closed square above any such cutoff.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {L : Set (Set Space)}

theorem fit_in_plane {z : TestPoint τ} (fit : HasFit K (timesOf hw hs z))
    {P : Set Space} (hp : IsPlane P) (h : Carries K w z.1 P) :
    ∀ i, K.curve (timesOf hw hs z i) ∈ P := by
  obtain ⟨p,u,v,X,Y,fit⟩ := fit
  obtain ⟨H,d,_,rfl⟩ := hp
  have e (j : Fin 4) : H (vertices K w z.1 j) = d := h j
  intro i
  fin_cases i
  · exact e 0
  · exact e 1
  · change H (K.curve (timesOf hw hs z 2)) = _
    rw [← fit.red]
    exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) X
  · exact e 2
  · exact e 3
  · change H (K.curve (timesOf hw hs z 5)) = _
    rw [← fit.blue]
    exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) Y

/-- The arcs from A to U and W to Z are on the given knot, including both
endpoints. I and J may be equal. -/
def WithinIntervals (K : Knot) (w : ℝ) (x : FrameBase τ) (I J : Set Space) : Prop :=
  ∀ i, ∀ t ∈ Icc (start x i) (start x i + gap w x i), K.curve t ∈ (if i then J else I)

/-- The order of the quantifiers fixes the plane and both intervals
before the lower bound on either level. -/
def IntervalSquares (K : Knot) : Prop :=
  ∃ τ H : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < H ∧
    ∃ P ∈ Support.planes K, SpannedByArcs K P ∧
    ∃ I J : Set Space, SectionInterval K P I ∧ SectionInterval K P J ∧
    ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (C : Bool → FrameBase τ → ℝ),
        (∀ i, Continuous (C i)) ∧ (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
        ∀ l ∈ levelsIn lo H, ∃ (x : FrameBase τ) (a b : Time),
            (∀ i, growth K hw hs x i * C i x = l i) ∧
            HasFit K (orderedTimes hw hs x a b) ∧ AheadHits K x a b ∧
            (∀ i, K.curve (orderedTimes hw hs x a b i) ∈ P) ∧ WithinIntervals K w x I J

def FixedSections (d : PinData K L) (I J : Set Space) : Prop :=
  SectionInterval K d.P I ∧ SectionInterval K d.P J ∧
  (∀ v ∈ d.B, v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J) ∧
  ∃ r : ℝ, 0 < r ∧ r ≤ d.H ∧
    ∀ k l, l ∈ levelsIn (d.lo k) r → ∀ z ∈ d.S k l, vertices K (d.W k) z.1 ∈ d.B →
      (∀ i, K.curve (timesOf (d.hw k) (d.hs k) z i) ∈ d.P) ∧
      WithinIntervals K (d.W k) z.1 I J

theorem PinData.fixed (d : PinData K L) : ∃ I J, FixedSections d I J := by
  obtain ⟨I,J,si,sj,ends,ε,he,arc⟩ := two_intervals d.ht d.listed d.sub d.conn d.tiny
  refine ⟨I,J,si,sj,ends,min d.H (ε/2),lt_min d.hH (half_pos he),min_le_left _ _,?_⟩
  intro k l hl z hz b
  have hl' : l ∈ levelsIn (d.lo k) d.H :=
    fun i => ⟨(hl i).1,(hl i).2.trans (min_le_left _ _)⟩
  obtain ⟨eq,fit,_⟩ := d.eqs k l hl' z hz
  refine ⟨fit_in_plane fit d.span.1 (fun j => (d.sub b j).2),?_⟩
  intro i
  apply arc _ (d.hw k) (d.hs k) z.1 b i
  by_contra! large
  have bd : l i ≤ ε / 2 := (hl i).2.trans (min_le_right _ _)
  nlinarith [(d.bc k i z.1).1,eq i]

theorem FixedSections.squares {d : PinData K L} {I J : Set Space} (h : FixedSections d I J) :
    IntervalSquares K := by
  obtain ⟨si,sj,_,r,hr,le,arcs⟩ := h
  refine ⟨d.τ,r,d.ht,d.ht',hr,d.P,d.listed,d.span,I,J,si,sj,?_⟩
  intro lo hlo _
  obtain ⟨k,hk⟩ := d.cofinal lo hlo
  refine ⟨d.W k,d.hw k,d.hs k,d.C k,d.cc k,d.bc k,?_⟩
  intro l hl
  have hl' : l ∈ levelsIn (d.lo k) r := fun i => ⟨hk.trans (hl i).1,(hl i).2⟩
  have hl'' : l ∈ levelsIn (d.lo k) d.H := fun i => ⟨(hl' i).1,(hl' i).2.trans le⟩
  obtain ⟨z,hz,b⟩ := d.hits k l hl''
  obtain ⟨eq,fit,ah⟩ := d.eqs k l hl'' z hz
  exact ⟨z.1,z.2.1,z.2.2.1,eq,fit,ah,arcs k l hl' z hz b⟩

theorem IntervalSquares.planes (h : IntervalSquares K) : PlaneSquares K := by
  obtain ⟨τ,H,ht,ht',hH,P,hp,sp,I,J,_,_,go⟩ := h
  refine ⟨τ,H,ht,ht',hH,?_⟩
  intro lo hlo le
  obtain ⟨w,hw,hs,C,cc,bc,all⟩ := go lo hlo le
  refine ⟨w,hw,hs,C,cc,bc,P,hp,sp,?_⟩
  intro l hl
  obtain ⟨x,a,b,eq,fit,ah,on,_⟩ := all l hl
  exact ⟨x,a,b,eq,fit,ah,on⟩

/-- A limiting collinear frame with the first two vertices coalescing
inherits the avoidance and two-sided contact statements for the fixed
rear level, even when the box varies along the sequence. -/
theorem BoundaryControl.at_limit {d : PinData K L} (h : BoundaryControl d)
    (n : ℕ) {α : Type*} {p : Filter α} [p.NeBot]
    {a : α → ℕ} {x : α → FrameBase d.τ} {x' : FrameBase d.τ} {l : LineParam}
    (xf : Tendsto (fun j => Rear.physicalFrame (d.hw (a j)) (d.hs (a j)) (x j)) p (𝓝 x'))
    (lf : Tendsto (fun j => wz K (d.hw (a j)) (d.hs (a j)) (x j)) p (𝓝 l))
    (eq : ∀ᶠ j in p, growth K (d.hw (a j)) (d.hs (a j)) (x j) true *
      d.C (a j) true (x j) = d.T n true)
    (zero : (x'.2 false).val = 0)
    (rear : (x'.2 true).val ∈ Ioo (0:ℝ) 1)
    (on : ∀ i, vertices K 0 x' i ∈ through K l) : Rear.BoundaryStraddling K L x' l :=
  h n x' l zero rear on (Rear.boundary_mem_slice K d.hw d.hs (fun b => d.C b true)
    xf lf eq zero on)

def PinnedTests (K : Knot) : Prop :=
  ∀ L : Set (Set Space), L.Countable → ∃ d : PinData K L,
    FromRays d ∧ BoundaryControl d ∧ ∃ I J, FixedSections d I J

theorem pinned_tests {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) : PinnedTests K := by
  intro L cl
  obtain ⟨d,raw,control⟩ := pin_all_positive h no bad cl
  exact ⟨d,raw,control,d.fixed⟩

theorem PinnedTests.squares (h : PinnedTests K) : IntervalSquares K := by
  obtain ⟨_,_,_,_,_,fixed⟩ := h ∅ countable_empty
  exact fixed.squares

end
end Tame.Ray.Box

module
public import SweepMoves
public import Slices
public import FourSides
public import FinalRectangle

/-!
# Sweeping a piecewise affine disk without an ambient bicollar

A strip is cut into affine trapezoids. Slide the bottom edge upward
as long as the right endpoint stays strictly below the top. The cells
above the last rising right endpoint form a fan at the top right.
Sweep that fan downward, then trade three sides of the remaining cell
for its right-hand edge. This handles contacts with vertices on the
strip boundaries without a genericity assumption.
-/
@[expose] public section
namespace WeakSakuma
open Set Relation Function Radial
noncomputable section

namespace Sweep.Box
variable {l r w b t u v : ℝ} {x y z : Plane} {d : Plane → R3}
  (B : Box d l r w b t)
include B

theorem fan (a : b ≤ x.1) (c : b ≤ x.2) (lt : x.2 < t)
    (chain : ReflTransGen (CellStep d l r b t) y z)
    (hy : y.2 = t) (xy : x.1 ≤ y.1) :
    z.2 = t ∧ x.1 ≤ z.1 ∧
      AmbientIsotopic (d '' track l r w b t x z.1) (d '' track l r w b t x y.1) := by
  induction chain with
  | refl => exact ⟨hy,xy,AmbientIsotopic.refl _⟩
  | @tail u v _ h ih =>
    obtain ⟨eq,le,iso⟩ := ih
    have ⟨_,_,left,right,_,k,_⟩ := h
    have eq' : v.2 = t := le_antisymm k (eq.ge.trans right)
    have h' : CellStep d l r b t (u.1,t) (v.1,t) := by
      rw [show (u.1,t) = u from Prod.ext rfl eq.symm,show (v.1,t) = v from Prod.ext rfl eq'.symm]
      exact h
    exact ⟨eq',le.trans left,(B.upper_move a c le lt h').trans iso⟩

theorem run (chain : ReflTransGen (CellStep d l r b t) x (t,t)) (lt : x.2 < t) :
    AmbientIsotopic (d '' track l r w b t x t) (d '' rectRim r w b t) := by
  induction chain using ReflTransGen.head_induction_on with
  | refl => exact (lt_irrefl t lt).elim
  | @head z y h tail ih =>
    by_cases k : y.2 < t
    · exact (B.bottom_move h k).trans (ih k)
    have eq : y.2 = t := le_antisymm h.2.2.2.2.2.1 (le_of_not_gt k)
    have fan := B.fan h.1 h.2.1 lt tail eq h.2.2.1
    have last : CellStep d l r b t z (y.1,t) := by
      rw [show (y.1,t) = y from Prod.ext rfl eq.symm]
      exact h
    exact fan.2.2.trans (B.last_move last lt)

theorem sweep_strip (chain : ReflTransGen (CellStep d l r b t) (b,b) (t,t)) :
    AmbientIsotopic (d '' rectRim l w b t) (d '' rectRim r w b t) := by
  rw [← start B.lr.le B.rw.le B.bt.le]
  exact B.run chain B.bt

end Sweep.Box

theorem sweep_left : LeftSweep := by
  intro d hd inj l r w b t lo lr rw hi bot bt top
  have chain := slices hd lo lr (rw.le.trans hi) bot bt top
  have step (z : ℝ) (path : ReflTransGen (SlabStep d l r b t) l z) :
      AmbientIsotopic (d '' rectRim l w b t) (d '' rectRim z w b t) := by
    induction path with
    | refl => exact AmbientIsotopic.refl _
    | @tail u v _ h ih =>
      obtain ⟨a,c,e,k⟩ := h
      have frame : Sweep.Box d u v w b t :=
        ⟨hd,inj,lo.trans a,c,e.trans_lt rw,hi,bot,bt,top⟩
      exact ih.trans (frame.sweep_strip k)
  exact step r chain

/-- Every polygonal disk in the stated finite affine square model
has ambiently unknotted boundary. No product neighborhood is given. -/
theorem SquareFilling.unknot {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    AmbientIsotopic (range a) roundCircle := by
  obtain ⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,iso⟩ := inner_rectangle D
  have eq : range a = D.d '' rectRim (-1) 1 (-1) 1 := by
    rw [← rim_rect,← range_comp,show D.d ∘ rim = a from funext D.edge]
  rw [eq]
  exact (four_sides sweep_left D.polyhedral D.inj hl hlr hr hb hbt ht).trans iso

theorem core_unknot {F : Domain → R3} (D : CoreSquare F) :
    AmbientIsotopic (core F) roundCircle := by
  have eq : core F = range (fun s : T => F (s,0)) := by
    ext z
    constructor
    · rintro ⟨⟨s,y⟩,hy,rfl⟩
      change y = 0 at hy
      subst y
      exact ⟨s,rfl⟩
    rintro ⟨s,rfl⟩
    exact ⟨(s,0),rfl,rfl⟩
  rw [eq]
  exact D.unknot

theorem conclusion_of_slope_disk {F : Domain → R3} {m : ℤ} (cf : Continuous F)
    (hi : InjOn F DoubleTube) (pl : ChartFormulas F) (D : SlopeSquare F m) :
    Conclusion F := by
  obtain ⟨g⟩ := core_square cf hi pl D
  exact ⟨⟨m,slope_embedding cf (unit_inj F hi) m,⟨D⟩⟩,⟨g⟩,core_unknot g⟩

theorem conclusion_iff_square {F : Domain → R3} (cf : Continuous F)
    (hi : InjOn F DoubleTube) (pl : ChartFormulas F) :
    Conclusion F ↔ ∃ m, Nonempty (SlopeSquare F m) := by
  constructor
  · rintro ⟨⟨m,_,D⟩,_⟩
    exact ⟨m,D⟩
  rintro ⟨m,⟨D⟩⟩
  exact conclusion_of_slope_disk cf hi pl D

theorem winding_one_without_collar {F : Domain → R3} (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (tower : ExteriorGeometry F)
    (realize : ∀ m, ExteriorDisk F m → Nonempty (SlopeSquare F m)) : Conclusion F := by
  obtain ⟨⟨m,_,disk⟩,_⟩ := winding_one_disks cf hi ho total tower
  exact conclusion_of_slope_disk cf hi pl (realize m disk).some

end
end WeakSakuma
end

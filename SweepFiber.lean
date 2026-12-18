module

public import ArrayEnds
public import SweepWindow
public import SweepThresholdArm
public import SweepSpliceDef
public import SweepRestrict
public import SweepDistance

@[expose] public section

/-!
# A neighborhood of all bases carrying the positive endpoint

For every other-color station over a base carrying P, splice it with P
before using the sign exclusions. All statements about a later mixed
hit refer to its own record, with exactly the same base and other hit.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

namespace Sweep

def later (A : ScaleArray K L) (rev : Bool) (t y : ℝ) (z : (A.test m n k).S) : Prop :=
  A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc t y

def good (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (t y : ℝ)
    (T₀ : (A.test m n k).B → ℝ) (z : (A.test m n k).S) : Prop :=
  Window (A.R 0).σ (T₀ ((A.test m n k).base z)) (A.mark z (!rev)) (A.mark z rev)
    (later A rev t y z)
    ((A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1))
    ((A.test m n k).side E.H E.d z.val (sweepAxis rev) 1)
    ((A.test m n k).sweepNonneg E z (!rev))

theorem good_open (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (T₀ : (A.test m n k).B → ℝ) (c : Continuous T₀) :
    IsOpen {z | good A E rev t y T₀ z} := by
  let D := A.test m n k
  have mark (b : Bool) : Continuous (fun z : D.S => A.mark z b) :=
    (D.value_cont b).comp continuous_subtype_val
  have closed (i : Fin 6) (u : ℝ) : IsClosed {z : D.S | D.side E.H E.d z.val i u} :=
    isClosed_closure.preimage ((D.time_cont i).comp continuous_subtype_val)
  have lc : IsClosed {z : D.S | later A rev t y z} :=
    ((SectionInterval.isClosed_of_listed A.pin.right A.pin.listed).union
      (isCompact_Icc.image (point_cont K rev)).isClosed).preimage (A.hitPoint_cont rev m n k)
  have ro : IsOpen {z : D.S | D.sweepNonneg E z (!rev)} := by
    simp only [sweepNonneg,setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
    exact (closed i _).isOpen_compl
  exact window_open (c.comp D.base_cont) (mark (!rev)) (mark rev) lc
    (closed _ _) (closed _ _) ro

/-- The two actual records share all four frame vertices and the
other-color hit including its station. The first mixed point is fixed. -/
structure Alternating (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (t y : ℝ) (p z : (A.test m n k).S) : Prop where
  first : (A.test m n k).base p ∈ connectedComponent (A.b (cell m n k))
  last : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))
  base : (A.test m n k).base p = (A.test m n k).base z
  middle : A.hitPoint (!rev) p = A.hitPoint (!rev) z
  station : A.mark p (!rev) = A.mark z (!rev)
  fixed : A.hitPoint rev p = point K rev t
  before : A.mark p rev < A.mark p (!rev)
  after : A.mark z (!rev) < A.mark z rev
  distinct : A.hitPoint rev z ≠ point K rev t
  location : later A rev t y z
  positive : (A.test m n k).side E.H E.d p.val (sweepAxis rev) 1
  danger : (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1) ∨
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1

def Blocked (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (t y : ℝ) (m n k : ℕ) : Prop :=
  ∃ p z : (A.test m n k).S, Alternating A E rev t y p z

theorem Alternating.strict {p z : (A.test m n k).S} (a : Alternating A E rev t y p z) :
    A.mark p rev + (A.R 0).σ ≤ A.mark z (!rev) ∧
    A.mark z (!rev) + (A.R 0).σ ≤ A.mark z rev ∧
    A.hitPoint rev z ∈ A.J ∪ point K rev '' Ioc t y := by
  have gp := A.sweep_gap p rev
  have gz := A.sweep_gap z rev
  rw [abs_of_neg (sub_neg.mpr a.before)] at gp
  rw [abs_of_pos (sub_pos.mpr a.after)] at gz
  refine ⟨by linarith only [gp,a.station],by linarith only [gz],?_⟩
  rcases a.location with h|⟨u,hu,eq⟩
  · exact Or.inl h
  exact Or.inr ⟨u,⟨hu.1.lt_of_ne (fun e => a.distinct (eq.symm.trans (congrArg _ e.symm))),
    hu.2⟩,eq⟩

end Sweep

open Sweep

theorem Persistent.at_fiber (h : Persistent A E rev x y s t) (splice : A.Spliced)
    (bounds : A.SweepRestrict E rev m n k)
    (T₀ : (A.test m n k).B → ℝ)
    (acc : ∀ (z : (A.test m n k).S) (i : Bool), A.hitPoint i z = point K rev t →
      |A.mark z i - T₀ ((A.test m n k).base z)| < (A.R 0).σ / 8)
    (safe : ¬ Blocked A E rev t y m n k)
    (w : (A.test m n k).S)
    (hw : (A.test m n k).base w ∈ connectedComponent (A.b (cell m n k)))
    (pw : A.hitPoint rev w = point K rev t)
    (z : (A.test m n k).S) (ez : (A.test m n k).base z = (A.test m n k).base w) :
    good A E rev t y T₀ z := by
  let D := A.test m n k
  obtain ⟨p,bp,rp,_,vp,pp,keep,_⟩ := splice E rev z w ez
  have hp : D.base p ∈ connectedComponent (A.b (cell m n k)) := (bp.trans ez).symm ▸ hw
  have hz : D.base z ∈ connectedComponent (A.b (cell m n k)) := ez.symm ▸ hw
  have fixed := pp.trans pw
  have pos : D.side E.H E.d p.val (sweepAxis rev) 1 := h.positive_side p hp fixed
  have gp := A.sweep_gap p rev
  rw [rp] at gp
  have pp' := acc p rev fixed
  rw [bp] at pp'
  have hs := A.control.pos.2.1
  have ne : sweepAxis (!rev) ≠ sweepAxis rev := by cases rev <;> decide
  unfold good
  apply window_at hs pp' gp (A.sweep_gap z rev)
  · intro lt neg
    exact bounds.below p hp (rp.trans_lt lt) pos ((keep _ ne _).mpr neg)
  · intro lt
    have nn := bounds.above p hp (lt.trans_eq rp.symm) pos
    rw [sweepNonneg,Bool.not_not] at nn ⊢
    exact fun i hi si => nn i hi ((keep i hi _).mpr si)
  intro lt gt after
  have first := lt.trans_eq rp.symm
  have gz := A.sweep_gap z rev
  rw [abs_of_neg (sub_neg.mpr lt)] at gp
  rw [abs_of_pos (sub_pos.mpr gt)] at gz
  have diff : A.hitPoint rev z ≠ point K rev t := by
    intro e
    have ep := (abs_lt.mp pp').1
    have ez' := (abs_lt.mp (acc z rev e)).2
    linarith only [ep,ez',gp,gz,hs]
  exact not_or.mp (fun bad => safe ⟨p,z,hp,hz,bp,vp,rp,fixed,first,gt,diff,after,pos,bad⟩)

end
end Tame.Ray.Box.Mixed

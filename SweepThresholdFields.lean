module

public import SweepThresholdArm
public import HitField

@[expose] public section

/-!
# Continuous sweep fields on the component times the full station interval

A continuous function on physical space separates the two closed sets
of mixed contacts. Pull it back using the continuous evaluation of the
perturbed ray, then interpolate between the two prescribed multipliers.
This also gives the extension to uncounted stations without selecting
any hit time at those stations.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

namespace Sweep

structure Fields (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (x y t : ℝ) (m n k : ℕ) (σ : ℝ) (T₀ : (A.test m n k).B → ℝ)
    (U : Set (A.test m n k).B) (r : ℝ) (T : (A.test m n k).B → ℝ)
    (f : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ) : Prop where
  marker : r ∈ Ioo t y ∧ 0 < height K E rev r
  contT : Continuous T
  above : ∀ b, T₀ b ≤ T b
  out : ∀ b, b ∉ U → lastStation K + 1 + σ ≤ T b
  near : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.hitPoint rev z ∈ point K rev '' Icc t r →
    (A.test m n k).base z ∈ U ∧ |A.mark z rev - T₀ ((A.test m n k).base z)| < σ/4 ∧
    T ((A.test m n k).base z) = T₀ ((A.test m n k).base z)
  cont : ∀ i, Continuous (f i)
  red : ∀ (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
    f (!rev) (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf (!rev) z) =
      ramp σ (T ((A.test m n k).base z) - A.mark z (!rev))
  blue : ∀ (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
    (A.hitPoint rev z ∈ A.I ∪ point K rev '' Icc x r ∧
      f rev (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf rev z) = -1 ∧
      ((A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 →
        A.hitPoint rev z ∈ point K rev '' Icc t r)) ∨
    (A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc r y ∧
      f rev (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf rev z) =
        ramp σ (T ((A.test m n k).base z) - A.mark z rev) ∧
      ¬ (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) (-1))

end Sweep

open Sweep

/-- Once the open restrictions and the station bound are known at the
last positive endpoint, the two fields on the full domain exist. -/
theorem Persistent.sweep (h : Persistent A E rev x y s t)
    (seam : A.Seamed) (m n k : ℕ) (σ : ℝ) (T₀ : (A.test m n k).B → ℝ)
    (cT : Continuous T₀) (U : Set (A.test m n k).B) (oU : IsOpen U)
    (atP : ∀ (z : (A.test m n k).S),
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      A.hitPoint rev z = point K rev t →
      (A.test m n k).base z ∈ U ∧ |A.mark z rev - T₀ ((A.test m n k).base z)| < σ/4) :
    ∃ (r : ℝ) (T : (A.test m n k).B → ℝ)
      (f : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ),
      Fields A E rev x y t m n k σ T₀ U r T f := by
  let D := A.test m n k
  let C := connectedComponent (A.b (cell m n k))
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  have compact : IsCompact {z : D.S | D.base z ∈ C} :=
    (isClosed_connectedComponent.preimage D.base_cont).isCompact
  have cm : Continuous (fun z : D.S => A.mark z rev) :=
    (D.value_cont rev).comp continuous_subtype_val
  obtain ⟨r,T,marker,ct,above,out,near⟩ := threshold compact
    (A.hitPoint_cont rev m n k) (point_cont K rev) D.base_cont cm cT oU h.positive
    (δ := σ/4) atP (lastStation K + 1 + σ)
  have xr : x < r := (h.interior.1.trans_le h.interior.2.1).trans marker.1.1
  obtain ⟨g,cg,_,left,right⟩ := h.arm.separate_hits ⟨xr,marker.1.2⟩ marker.2
  obtain ⟨w,cw,ev⟩ := A.field_on_hits m n k rev (seam m n k) g cg
  let R : ↥C × Station K → ℝ := fun p => ramp σ (T p.1.val - p.2.val)
  have cr : Continuous R := (ramp_cont σ).comp
    ((ct.comp continuous_fst.subtype_val).sub continuous_snd.subtype_val)
  let B : ↥C × Station K → ℝ := fun p => w p * (R p + 1) - 1
  have cb : Continuous B := (cw.mul (cr.add continuous_const)).sub continuous_const
  let f : Bool → ↥C × Station K → ℝ := fun i => if i = rev then B else R
  refine ⟨r,T,f,marker,ct,above,out,near,?_,?_,?_⟩
  · intro i
    unfold f
    split <;> assumption
  · intro z hz
    have ne : (!rev) ≠ rev := by cases rev <;> decide
    unfold f
    rw [if_neg ne]
    rfl
  intro z hz
  have on : A.hitPoint rev z ∈ A.P := ((A.pin.universal _ E).1 z hz).1 _
  have e : w (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf rev z) = g (A.hitPoint rev z) := ev z hz
  rcases h.split_hit marker.1 z hz with ⟨loc,sign⟩|⟨loc,sign⟩
  · refine Or.inl ⟨loc,?_,sign⟩
    simp only [f,if_true,B,e,left _ loc on,zero_mul,zero_sub]
  refine Or.inr ⟨loc,?_,sign⟩
  simp only [f,if_true,B,e,right _ loc on,one_mul,add_sub_cancel_right]
  rfl

end
end Tame.Ray.Box.Mixed

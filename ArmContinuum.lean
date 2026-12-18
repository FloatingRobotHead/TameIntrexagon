module

public import FixedArmShift
public import HitTargets

@[expose] public section

/-! A connected subset of the mixed hits which contains two contacts on
the fixed arm must contain the entire intervening arc. Going around the
other way would join the two distinct section components. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

def point (K : Knot) (rev : Bool) (t : ℝ) := K.curve (orientTime rev t)

theorem point_cont (K : Knot) (rev : Bool) : Continuous (point K rev) := by
  apply K.continuous.comp
  cases rev
  · exact continuous_id
  exact continuous_neg

theorem point_ne (K : Knot) (rev : Bool) (h : s < t) (ht : t < s+1) :
    point K rev s ≠ point K rev t := by
  cases rev
  · exact knot_distinct K h ht
  exact (knot_distinct K (neg_lt_neg h) (by linarith)).symm

namespace FixedArm
variable (arm : FixedArm A E rev x y)
include arm

theorem injective : InjOn (point K rev) (Icc x y) := by
  intro s hs t ht eq
  rcases lt_trichotomy s t with h|h|h
  · exact (point_ne K rev h (by linarith [arm.short,ht.2,hs.1]) eq).elim
  · exact h
  exact (point_ne K rev h (by linarith [arm.short,hs.2,ht.1]) eq.symm).elim

theorem between {C : Set Space} (closed : IsClosed C) (sub : C ⊆ range K.curve ∩ A.P)
    (xs : x ≤ s) (ty : t ≤ y) (st : s ≤ t)
    (hs : point K rev s ∈ C) (ht : point K rev t ∈ connectedComponentIn C (point K rev s)) :
    ∀ u ∈ Icc s t, point K rev u ∈ C := by
  have lift : point K rev t ∈ connectedComponentIn (range K.curve ∩ C) (point K rev s) :=
    connectedComponentIn_mono _ (show C ⊆ range K.curve ∩ C from fun _ h => ⟨(sub h).1,h⟩) ht
  obtain ⟨w,eq,on⟩ := K.section_interval closed hs lift
  let v := orientTime rev w
  have ev : point K rev v = point K rev t := by
    unfold point v
    rwa [orientTime_twice]
  have incl (u) (hu : u ∈ uIcc s v) : point K rev u ∈ C := by
    apply on
    have mem : orientTime rev u ∈ uIcc (orientTime rev s) (orientTime rev v) := by
      cases rev
      · exact hu
      simp only [orientTime,if_true,mem_uIcc]
      rw [mem_uIcc] at hu
      exact hu.elim (fun h => Or.inr ⟨neg_le_neg h.2,neg_le_neg h.1⟩)
        (fun h => Or.inl ⟨neg_le_neg h.2,neg_le_neg h.1⟩)
    unfold v at mem
    rwa [orientTime_twice] at mem
  rcases le_or_gt t v with tv|vt
  · rw [uIcc_of_le (st.trans tv)] at incl
    exact fun _ hu => incl _ ⟨hu.1,hu.2.trans tv⟩
  have long := le_of_not_gt fun short => point_ne K rev vt short ev
  have vx : v ≤ y-1 := by linarith
  have yx : y-1 < x := by linarith [arm.short]
  rw [uIcc_of_ge (vx.trans (yx.le.trans xs))] at incl
  have arc : point K rev '' Icc (y-1) x ⊆ range K.curve ∩ A.P := by
    rintro _ ⟨u,hu,rfl⟩
    exact sub (incl u ⟨vx.trans hu.1,hu.2.trans xs⟩)
  have e : point K rev (y-1) = point K rev y := by
    simpa [sub_eq_add_neg,point] using curve_shift K rev y (-1)
  have joined := (isPreconnected_Icc.image _ (point_cont K rev).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (right_mem_Icc.mpr yx.le)) arc
    (mem_image_of_mem _ (left_mem_Icc.mpr yx.le))
  rw [e] at joined
  have bad := A.pin.right.outside A.pin.left arm.distinct.symm arm.last
  rw [A.pin.left.join arm.first] at bad
  exact (bad joined).elim

end FixedArm
end
end Tame.Ray.Box.Mixed

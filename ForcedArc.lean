module

public import ArmRequests
public import HitComponent

@[expose] public section

/-!
# The forced component of the actual curve

A hit set for one color is compact. One of its components meets both
request sets. Its projection in the fixed arm fills the entire interval
between the two requests, including both endpoints. The interval is
allowed to be a singleton.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

structure Forced (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (x y s t : ℝ) (m n k : ℕ) : Prop where
  acc : A.Accurate E rev m n k
  fields : A.FieldRecords E rev m n k
  requests : Requests (height K E rev) x y (demands A E rev x y 1 m n k)
    (demands A E rev x y (-1) m n k)
  conflict : Conflict (height K E rev) x y (demands A E rev x y 1 m n k)
    (demands A E rev x y (-1) m n k) s t
  full : ∀ u ∈ Icc s t, point K rev u ∈ A.allHits rev m n k
  left : ∃ (z : (A.test m n k).S) (i j : Fin 6), A.hitPoint rev z = point K rev s ∧
    A.LateRecord E rev 1 i j z
  right : ∃ (z : (A.test m n k).S) (i j : Fin 6), A.hitPoint rev z = point K rev t ∧
    A.LateRecord E rev (-1) i j z

theorem FixedArm.forced (arm : FixedArm A E rev x y) (seam : A.Seamed)
    (acc : A.Accurate E rev m n k) (fields : A.FieldRecords E rev m n k) :
    ∃ s t, Forced A E rev x y s t m n k := by
  have R := arm.on_requests acc
  obtain ⟨X,hX,Y,hY,conn⟩ := fields.same_component seam
  obtain ⟨s,hs,es,_⟩ := arm.locate acc (.inl rfl) hX
  obtain ⟨t,ht,et,_⟩ := arm.locate acc (.inr rfl) hY
  subst X Y
  have neg : s ∈ demands A E rev x y 1 m n k := ⟨hs.1,hX⟩
  have pos : t ∈ demands A E rev x y (-1) m n k := ⟨ht.1,hY⟩
  have le := R.ordered neg pos
  have full := arm.between (A.hits_compact rev m n k).isClosed
    (fun _ h => A.hits_on rev h E) hs.1.1 ht.1.2 le (A.target_sub E rev _ _ _ _ hX) conn
  have flat : Icc s t ⊆ contacts (height K E rev) x y := by
    intro u hu
    have on := (A.hits_on rev (full _ hu) E).2
    rw [E.plane] at on
    exact ⟨⟨hs.1.1.trans hu.1,hu.2.trans ht.1.2⟩,sub_eq_zero.mpr on⟩
  have meet := isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr le) flat
    (right_mem_Icc.mpr le)
  have bad := fun sel => selector_no_overlap sel neg pos hs meet
  obtain ⟨u,v,c⟩ := R.conflict bad
  obtain ⟨rfl,rfl⟩ := c.unique neg pos meet
  exact ⟨_,_,acc,fields,R,c,full,acc _ (.inl rfl) _ hX,acc _ (.inr rfl) _ hY⟩

theorem FixedArm.tail (arm : FixedArm A E rev x y) (seam : A.Seamed)
    (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, ∃ s t, Forced A E rev x y s t m n k := by
  filter_upwards [ScaleArray.accurate mix no ready n,mix.field_records no ready n]
    with k acc field
  exact arm.forced seam acc field

end
end Tame.Ray.Box.Mixed

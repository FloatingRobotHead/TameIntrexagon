module

public import HitKeys
public import HitComponent

@[expose] public section

/-!
# Joint continuation before projecting to the knot

On each sufficiently late test two signed records lie in one component
of the recorded frame and station pairs. The image of that whole
component under continuous evaluation connects the corresponding hits.
-/
namespace Tame.Ray.Box
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {m n k : ℕ} {E : PlaneEquation A.P} {rev : Bool}

namespace ScaleArray

def LiftedConnection (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (m n k : ℕ) : Prop :=
  ∃ (z w : (A.test m n k).S) (i j r s : Fin 6),
    A.LateRecord E rev 1 i j z ∧ A.LateRecord E rev (-1) r s w ∧
    A.key rev w ∈ connectedComponentIn (A.keys rev m n k) (A.key rev z) ∧
    ∃ h : (A.test m n k).B × Station K → Space, Continuous h ∧
      (∀ v : (A.test m n k).S, h (A.key rev v) = A.hitPoint rev v) ∧
      h '' connectedComponentIn (A.keys rev m n k) (A.key rev z) ⊆
        connectedComponentIn (A.allHits rev m n k) (A.hitPoint rev z) ∧
      A.hitPoint rev w ∈ connectedComponentIn (A.allHits rev m n k) (A.hitPoint rev z)

theorem KeyLift {z w : (A.test m n k).S} {i j r s : Fin 6}
    (hz : A.LateRecord E rev 1 i j z) (hw : A.LateRecord E rev (-1) r s w)
    (path : A.key rev w ∈ connectedComponentIn (A.keys rev m n k) (A.key rev z))
    (seam : A.Seamed) :
    A.LiftedConnection E rev m n k := by
  obtain ⟨h,ch,ev⟩ := (A.test m n k).continuous_hit rev (seam m n k)
  have eq (v : (A.test m n k).S) : h (A.key rev v) = A.hitPoint rev v := ev v
  let C := connectedComponentIn (A.keys rev m n k) (A.key rev z)
  have sub : h '' C ⊆ A.allHits rev m n k := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨v,hv,rfl⟩ := connectedComponentIn_subset _ _ ht
    exact ⟨v,hv,(eq v).symm⟩
  have mem : A.hitPoint rev z ∈ h '' C :=
    ⟨A.key rev z,mem_connectedComponentIn ⟨z,hz.1.1,rfl⟩,eq z⟩
  have pre : IsPreconnected C := isPreconnected_connectedComponentIn
  have carry := (pre.image h ch.continuousOn).subset_connectedComponentIn mem sub
  exact ⟨z,w,i,j,r,s,hz,hw,path,h,ch,eq,carry,carry ⟨A.key rev w,path,eq w⟩⟩

end ScaleArray

theorem MixedEnds.lift (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (n : ℕ) (seam : A.Seamed) :
    ∀ᶠ k in atTop, A.LiftedConnection E rev m n k := by
  filter_upwards [mix.field_records no ready n,mix.axis_records no ready n,
    mix.opposite_records no ready n] with k field ax op
  obtain ⟨_,⟨z,⟨gap,i,j,zero,s⟩,rfl⟩,_,⟨w,⟨_,l,r,_,t⟩,rfl⟩,path⟩ := field.same_keys
  have earlier := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
  have signed : A.Signed E (if rev ∧ j ≠ 5 then -1 else 1)
      (if ¬rev ∧ i ≠ 0 then -1 else 1) i j z := by
    have mir : ∀ a, mirrorLabel a = 0 ↔ a = 5 := by decide
    cases rev <;> simp [firstLabel,mir] at zero <;> simpa [zero] using s
  have other := op l r w (by cases rev <;> simpa using t)
  exact ScaleArray.KeyLift (ax rev i j z signed earlier).2 other path seam

end
end Tame.Ray.Box

module

public import PersistentArc
public import HitLift

@[expose] public section

/-!
# Lifting the entire forced interval

The same component of frame and station pairs contains records of
both endpoint signs. Its continuous spatial image equals the full
fixed arc, including in the singleton case.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

def LiftedArc (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (s t : ℝ) (m n k : ℕ) : Prop :=
  ∃ (z w : (A.test m n k).S) (i j r l : Fin 6),
    A.LateRecord E rev 1 i j z ∧ A.LateRecord E rev (-1) r l w ∧
    A.hitPoint rev z = point K rev s ∧ A.hitPoint rev w = point K rev t ∧
    A.key rev w ∈ connectedComponentIn (A.keys rev m n k) (A.key rev z) ∧
    ∃ f : (A.test m n k).B × Station K → Space, Continuous f ∧
      (∀ v : (A.test m n k).S, f (A.key rev v) = A.hitPoint rev v) ∧
      f '' connectedComponentIn (A.keys rev m n k) (A.key rev z) = point K rev '' Icc s t

private theorem compact_piece {X : Type} [TopologicalSpace X] {S : Set X} {z : X}
    (cs : IsCompact S) (hz : z ∈ S) : IsCompact (connectedComponentIn S z) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  rw [connectedComponentIn_eq_image hz]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem Forced.lifted (h : Forced A E rev x y s t m n k) (arm : FixedArm A E rev x y)
    (lift : A.LiftedConnection E rev m n k) : LiftedArc A E rev s t m n k := by
  obtain ⟨z,w,i,j,r,l,hz,hw,path,f,cf,ev,carry,_⟩ := lift
  let V := connectedComponentIn (A.keys rev m n k) (A.key rev z)
  let C := f '' V
  have mz : A.key rev z ∈ A.keys rev m n k := ⟨z,hz.1.1,rfl⟩
  have cl : IsClosed C := ((compact_piece (A.keys_compact rev m n k) mz).image cf).isClosed
  have pc : IsPreconnected C := isPreconnected_connectedComponentIn.image f cf.continuousOn
  have sub : C ⊆ range K.curve ∩ A.P :=
    fun _ hw' => A.hits_on rev (connectedComponentIn_subset _ _ (carry hw')) E
  obtain ⟨u,hu,eu,_⟩ := arm.locate h.acc (.inl rfl) hz.target_mem
  obtain ⟨v,hv,ev',_⟩ := arm.locate h.acc (.inr rfl) hw.target_mem
  have mu : point K rev u ∈ C :=
    ⟨A.key rev z,mem_connectedComponentIn mz,(ev z).trans eu.symm⟩
  have mv : point K rev v ∈ C := ⟨A.key rev w,path,(ev w).trans ev'.symm⟩
  have neg : u ∈ demands A E rev x y 1 m n k := ⟨hu.1,by rw [mem_preimage,eu]; exact hz.target_mem⟩
  have pos : v ∈ demands A E rev x y (-1) m n k := ⟨hv.1,by rw [mem_preimage,ev']; exact hw.target_mem⟩
  have le := h.requests.ordered neg pos
  have full := arm.between cl sub hu.1.1 hv.1.2 le mu
    (pc.subset_connectedComponentIn mu (Subset.refl C) mv)
  have flat : Icc u v ⊆ contacts (height K E rev) x y := by
    intro q hq
    have on := (sub (full _ hq)).2
    rw [E.plane] at on
    exact ⟨⟨hu.1.1.trans hq.1,hq.2.trans hv.1.2⟩,sub_eq_zero.mpr on⟩
  have meet := isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr le) flat
    (right_mem_Icc.mpr le)
  obtain ⟨rfl,rfl⟩ := h.conflict.unique neg pos meet
  refine ⟨z,w,i,j,r,l,hz,hw,eu.symm,ev'.symm,path,f,cf,ev,Subset.antisymm ?_ ?_⟩
  · rw [← h.hit_component,eu]
    exact carry
  exact image_subset_iff.mpr full

theorem Persistent.lifted (h : Persistent A E rev x y s t) (seam : A.Seamed)
    (no : ¬ HasTrefoilHexagon K) (m : ℕ) (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, LiftedArc A E rev s t m n k := by
  filter_upwards [h.exact_hits m ready n,h.mixed.lift no ready n seam] with k hit lift
  exact hit.1.lifted h.arm lift

end
end Tame.Ray.Box.Mixed

module

public import HitUnavoidable

@[expose] public section

/-!
# A common component of pairs of frames and stations

A continuous function on the full space of pairs restricts to an
admissible field as soon as its values on recorded pairs are signs.
The seam condition is unnecessary for this part.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool)

def key (rev : Bool) (z : (A.test m n k).S) : (A.test m n k).B × Station K :=
  ((A.test m n k).base z, (A.test m n k).stationOf rev z)

def keys (rev : Bool) (m n k : ℕ) : Set ((A.test m n k).B × Station K) :=
  (A.key (m := m) (n := n) (k := k) rev) ''
    {z | (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))}

def keyTarget (u : ℝ) (m n k : ℕ) : Set ((A.test m n k).B × Station K) :=
  (A.key (m := m) (n := n) (k := k) rev) ''
    {z | A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) ∧
      ∃ i j, firstLabel rev i j = 0 ∧ A.Signed E (if rev then 1 else u) (if rev then u else 1) i j z}

theorem key_cont (m n k : ℕ) :
    Continuous (A.key (m := m) (n := n) (k := k) rev) := by
  refine (A.test m n k).base_cont.prodMk ?_
  exact (((A.test m n k).value_cont rev).comp continuous_subtype_val).subtype_mk _

theorem keys_compact (m n k : ℕ) : IsCompact (A.keys rev m n k) := by
  letI := isCompact_iff_compactSpace.mp (A.test m n k).compact
  exact (isClosed_connectedComponent.preimage (A.test m n k).base_cont).isCompact.image
    (A.key_cont rev m n k)

theorem keyTarget_compact (u : ℝ) (m n k : ℕ) : IsCompact (A.keyTarget E rev u m n k) := by
  let D := A.test m n k
  letI := isCompact_iff_compactSpace.mp D.compact
  have cm (r : Bool) : Continuous (fun z : D.S => A.mark z r) :=
    (D.value_cont r).comp continuous_subtype_val
  have cg := isClosed_le ((cm rev).add (continuous_const (y := (A.R 0).σ))) (cm (!rev))
  apply IsCompact.image _ (A.key_cont rev m n k)
  apply IsClosed.isCompact
  simp only [setOf_and,setOf_exists]
  exact cg.inter (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun j => isClosed_const.inter (A.closed_signed E m n k _ _ i j))

variable {A E rev}

theorem FieldRecords.same_keys (R : A.FieldRecords E rev m n k) :
    ∃ x ∈ A.keyTarget E rev 1 m n k, ∃ y ∈ A.keyTarget E rev (-1) m n k,
      y ∈ connectedComponentIn (A.keys rev m n k) x := by
  apply common_hit_component (A.keys rev m n k) (fun a => A.keyTarget E rev a m n k)
    (A.keys_compact rev m n k) (fun a => (A.keyTarget_compact E rev a m n k).isClosed)
  intro f cf sign
  let g : ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ :=
    fun x => f (x.1.val,x.2)
  have cg : Continuous g :=
    cf.comp (continuous_fst.subtype_val.prodMk continuous_snd)
  obtain ⟨z,inside,i,j,a,eq,_,r⟩ :=
    R g cg (fun v h => sign (A.key rev v) ⟨v,h,rfl⟩)
  refine ⟨A.key rev z,⟨z,inside,rfl⟩,?_⟩
  change a = f (A.key rev z) at eq
  rw [← eq]
  exact ⟨z,⟨r.2.1,i,j,r.2.2.1,r.1⟩,rfl⟩

end
end Tame.Ray.Box.ScaleArray

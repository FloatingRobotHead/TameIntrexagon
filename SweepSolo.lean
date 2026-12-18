module

public import SweepBracket

@[expose] public section

/-!
# Only one active position in the second record

After pairing the positive first hit with the shared station, all
columns except the mixed hit have nonnegative angular sign. At the other
record the station order is reversed. The positive-axis and opposite
requests then exclude every second active position, including any of
the four frame positions.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle ConeTest Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {m n k : ℕ}

namespace ConeTest

variable {P : Set Space} {D : ConeTest K} {z : D.S}

def Solo (D : ConeTest K) (P : Set Space) (z : D.S) (b : Bool) : Prop :=
  ∀ i : Fin 6, K.curve (D.time z.val i) ∈ K.activeImage P ↔ i = sweepAxis b

theorem active_signed (E : PlaneEquation P) (hp : IsClosed P) (i : Fin 6)
    (act : K.curve (D.time z.val i) ∈ K.activeImage P) :
    D.side E.H E.d z.val i (Model.orient i) ∨
      D.side E.H E.d z.val i (-Model.orient i) := by
  have hr := active_access (E := E) hp act
  rw [access_curve,access_curve] at hr
  simp only [side, Displacement.upAt, mem_closure_iff_frequently,
    mem_setOf_eq, Model.orient]
  split
  · exact hr
  · rw [neg_neg]
    exact hr.symm

theorem Solo.flat (hp : IsClosed P) {b : Bool} (h : D.Solo P z b)
    (on : ∀ i, K.curve (D.time z.val i) ∈ P) {i : Fin 6} (ne : i ≠ sweepAxis b) :
    ∀ᶠ u in 𝓝 (D.time z.val i), K.curve u ∈ P := by
  have inactive := mt (h i).mp ne
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at inactive
  exact mem_interior_iff_mem_nhds.mp (by_contra (fun no => inactive ⟨on i,no⟩))

end ConeTest

namespace ScaleArray

def SoloRecord (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (z : (A.test m n k).S) : Prop :=
  ((A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1) ∧
    (¬ (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) 1) ∧
    (A.test m n k).Solo A.P z (!rev)) ∨
  ((A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 ∧
    (A.test m n k).Solo A.P z rev)

end ScaleArray

namespace MixedEnds
variable (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K) (ready : A.Ready m)
include mix no ready

theorem sweep_solo (n : ℕ) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      A.mark z (!rev) < A.mark z rev → (A.test m n k).sweepNonneg E z (!rev) →
      ((A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1) ∨
        (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1) →
      A.SoloRecord E rev z := by
  filter_upwards [mix.axis_records no ready n,mix.opposite_records no ready n] with k ax op
  intro z hz first bound sides
  let D := A.test m n k
  have hp := listed_closed A.pin.listed
  have on (i : Fin 6) : K.curve (D.time z.val i) ∈ A.P :=
    ((A.pin.universal _ E).1 z hz).1 _
  have opposite (i j : Fin 6)
      (s : A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) i j z) : False :=
    lt_asymm first ((lt_add_of_pos_right _ A.control.pos.2.1).trans_le (op i j z s).2.1)
  rw [sweepNonneg, Bool.not_not] at bound
  rcases sides with red|blue
  · have ne : sweepAxis (!rev) ≠ sweepAxis rev := by cases rev <;> decide
    have o : -Model.orient (sweepAxis (!rev)) = 1 := by
      cases rev <;> simp [sweepAxis,Model.orient]
    have np := bound _ ne
    rw [o] at np
    refine Or.inl ⟨red,np,fun i => ⟨?_,?_⟩⟩
    · intro act
      by_contra notred
      have pos := active_signed (z := z) E hp i act
      cases rev
      · have lt : i < 5 := (show ∀ j : Fin 6, j ≠ 5 → j < 5 by decide) i notred
        rcases pos with h|h
        · have bad := (ax true i 5 z ⟨hz,lt,by simpa using h,
            by simpa [sweepAxis,Model.orient] using red⟩ first).1
          cases bad
        · exact opposite i 5 ⟨hz,lt,by simpa using h,by simpa [sweepAxis,Model.orient] using red⟩
      · have lt : 0 < i := Fin.pos_of_ne_zero notred
        rcases pos with h|h
        · have bad := (ax false 0 i z ⟨hz,lt,by simpa [sweepAxis,Model.orient] using red,
            by simpa using h⟩ first).1
          cases bad
        · exact opposite 0 i ⟨hz,lt,by simpa [sweepAxis,Model.orient] using red,by simpa using h⟩
    · rintro rfl
      exact side_active hp E (on _) red
  · refine Or.inr ⟨blue,fun i => ⟨?_,?_⟩⟩
    · intro act
      by_contra notblue
      have h := (active_signed (z := z) E hp i act).resolve_right (bound i notblue)
      cases rev
      · have lt : 0 < i := Fin.pos_of_ne_zero notblue
        exact opposite 0 i ⟨hz,lt,by simpa [sweepAxis,Model.orient] using blue,by simpa using h⟩
      · have lt : i < 5 := (show ∀ j : Fin 6, j ≠ 5 → j < 5 by decide) i notblue
        exact opposite i 5 ⟨hz,lt,by simpa using h,by simpa [sweepAxis,Model.orient] using blue⟩
    · rintro rfl
      exact side_active hp E (on _) blue

end MixedEnds
end
end Tame.Ray.Box

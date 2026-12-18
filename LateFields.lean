module

public import LateRecords
public import MixedRequest
public import RecordRecovery

@[expose] public section

/-!
# Continuous fields on the mixed arm

At each sufficiently late test a single threshold serves all continuous
fields, even if the field is chosen after inspecting the test. The
evaluation is on the original component and the actual station of the
nearer color. Its sign and the angular partner are read on one record.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}

theorem ScaleArray.projectFive_one (A : ScaleArray K L) (z : (A.test m n k).S)
    (rev : Bool) (i j : Fin 6) :
    A.projectFive z rev i j 1 = A.clock6 z (if rev then 5 else 2) := by
  cases rev <;> simp [projectFive,fiveTimes,fiveIdx,fiveProjection]

def ScaleArray.FieldRecords (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop :=
  ∀ f : ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ, Continuous f →
    (∀ (z : (A.test m n k).S)
      (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
      let a := f (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf rev z)
      a = 1 ∨ a = -1) →
    ∃ z : (A.test m n k).S,
    ∃ inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)),
    ∃ (i j : Fin 6) (a : ℝ),
      a = f (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf rev z) ∧
      (a = 1 ∨ a = -1) ∧ A.LateRecord E rev a i j z

theorem MixedEnds.field_records (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, A.FieldRecords E rev m n k := by
  filter_upwards [mix.axis_records no ready n,mix.opposite_records no ready n] with k ax op
  intro f cf sign
  obtain ⟨z,inside,b,i,j,a,eq,sg,lt,s⟩ := A.mixed_request m n k E rev f cf sign
  refine ⟨z,inside,i,j,a,eq,sg,?_⟩
  rcases sg with rfl|rfl
  · exact (ax b i j z (by simpa using s) lt).2
  · apply op i j z
    cases rev <;> simpa using s

end
end Tame.Ray.Box
